#!/usr/bin/env python3
"""Parallel + cached test/audit execution for scripts/verify.sh.

This driver changes *how* checks are scheduled, never *what* is
checked:

- Every test file under tests/ still runs twice (plain, then with the
  environment audit appended), every output still gets the warning /
  axiom-allowlist / FORBIDDEN_DECL checks, and any failure fails the
  gate.  Jobs run in parallel (VERIFY_JOBS, default min(nproc, 4))
  and all failures are reported in deterministic sorted order.
- Successful jobs may be cached under .lake/verify-cache/v1/.  A cache
  key covers the job kind, the test file, the transitive in-repo
  import closure (source and olean hashes), lean-toolchain,
  lakefile.lean, lake-manifest.json, scripts/verify.sh and this
  driver (audit snippet and allowlist live there / are passed in).
  Failures are never cached; corrupt entries are misses; cached
  output is replayed and re-checked, never trusted as a boolean.
  VERIFY_NO_CACHE=1 disables the cache entirely (CI / release gate).
- The axiom audit is cached as a whole under the same key discipline
  over all src/+proofs/ modules; the module-completeness check
  (every src/proofs .lean file imported and audited) runs every time.

Token scan and `lake build` stay in verify.sh and are never cached.
"""
import concurrent.futures
import hashlib
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
CACHE = ROOT / ".lake" / "verify-cache" / "v1"
ALLOWED = set(os.environ.get(
    "ALLOWED_AXIOMS", "propext Quot.sound Classical.choice").split())
NO_CACHE = os.environ.get("VERIFY_NO_CACHE") == "1"
TIMING = os.environ.get("VERIFY_TIMING") == "1"
AUDIT_SNIPPET = os.environ.get("AUDIT_SNIPPET", "")

MODULE_DIRS = {"AxiomLang": "src", "AxiomVM": "src", "AxiomProofs": "proofs"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha(path: pathlib.Path) -> str:
    return sha(path.read_bytes()) if path.exists() else "MISSING"


def module_file(module: str):
    root = module.split(".")[0]
    if root not in MODULE_DIRS:
        return None
    return ROOT / MODULE_DIRS[root] / (module.replace(".", "/") + ".lean")


def olean_file(module: str):
    return ROOT / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")


# Leading whitespace is allowed: Lean accepts an indented `import`
# (measured: `  import AxiomLang.Core` elaborates, exit 0), so the
# old `^import` missed such imports and the changed dependency would
# not invalidate a cached test/audit result (stale hit).  R17-8(f).
# A block comment on the same line is honoured by Lean too
# (measured: `/- c -/ import Init` elaborates, exit 0), so the scan
# first blanks comments/strings (nested /- -/, --, "...", raw
# strings, Char literals, «...») and only then applies the regex.
# Lean also accepts several imports on one line (measured:
# `import AxiomLang.Core import AxiomLang.Surface` elaborates and
# the second module's definitions resolve, exit 0), so the regex
# is not line-anchored: it finds every `import` in the blanked
# text (R20-2; the old `^\s*import` with re.M dropped the second
# import on the same line).  `import` is a reserved keyword, so
# after blanking it can only occur as the import command; a match
# the elaborator would reject (e.g. after a doc comment, which
# Lean refuses with a parse error) only widens the closure, which
# is conservative (extra cache misses, never stale hits).  The one
# direction that must never happen is blanking real code: a '"'
# Char literal must not open a phantom string, hence Char literals
# are blanked first (same bug class as ANTITHESIS section K in
# verify.sh).
IMPORT_RE = re.compile(r"\bimport\s+([A-Za-z0-9_.«»-]+)")

# Elaboration-time execution (R19-3): `#eval` is not the only way a
# file can run code while it is elaborated.  `run_cmd` runs
# MetaM/CommandElabM code at elaboration time and can do arbitrary
# IO without any `#eval` in the file (measured: a file with only
# `run_cmd do IO.FS.readFile ...` flips exit 0/1 with the content
# of the file it reads, Lean 4.36.0).  The `elab` command defines
# elaborators that run at their use sites.  A seed containing any
# of these is therefore keyed on every .lean file, exactly like a
# `#eval` seed.  Since R40-1 the check is on text stripped of
# comments and strings, so a token inside a comment/string no
# longer widens the key (and a `]` inside a string can no longer
# hide a later token).  Residual (R17-8(h)): an elaborator or macro
# imported from another module can read files outside the repo
# that no key covers; closing that needs a sandbox, and CI /
# release runs use VERIFY_NO_CACHE=1.
# R28-DRV (lane1 fix, applied with Ren approval, thread 11 seq282):
# the old pattern missed three elaboration-time IO routes that
# lane3/lane4 confirmed by direct execution (Lean 4.36.0):
#  - `elab_rules` (research (57)): `\belab\b` cannot match because
#    the character after `elab` is `_`, a word character.
#  - attribute-registered elaborators (research (59) §5, R33-3):
#    `@[term_elab foo]`, `@[command_elab foo]`, `@[tactic foo]`,
#    and the command form `attribute [term_elab foo] decl`
#    (the `@\[`-only pattern of (59) §5 cannot match the command
#    form, per R33-3).  A bare `\btactic\b` is NOT added: it would
#    also match ordinary tactic blocks, so the pattern requires
#    the attribute context `@[` or `attribute [` .
#  - `macro_rules` (research (61)): a macro defined in the seed
#    can expand to elaboration-time IO at its use site.
#  - `initialize` / `builtin_initialize` (research (56), R28-3b):
#    run at import time; a seed that declares one is keyed widely.
# R40-1 (lane3, accepted by lane1): the attribute alternative
# `[^\]]*?` stops at a `]` inside a string literal, so
# `@[deprecated "x]y", term_elab z]` slipped past.  Fix: apply
# the regex to `strip_lean_comments_and_strings` output (see the
# call site below).  Comments/strings can no longer widen the key
# either, which is a precision improvement, not a relaxation:
# non-code cannot execute.  Scope note: every token in this
# pattern is a command/attribute-level form, so a token hidden
# inside a string interpolation cannot itself be the trigger;
# if a future token could occur inside a term, the strip
# function would need interpolation-aware handling.
# Duet seq217 (accepted by lane1): `run_meta`, `run_elab`,
# `simproc`, `simproc_decl`, `dsimproc` also run elaboration-time
# IO and were missed.  Added below.  `run_cmd` does not cover
# `run_meta`/`run_elab` (`\brun_cmd\b` needs the literal word).
# Every added alternative only widens the cache key (more cache
# misses, never a stale hit), so this is a strengthening, not a
# relaxation, of the gate.  Residual, unchanged: R17-8(h)
# (imported elaborator/macro reading files outside the repo --
# no seed token exists to match; needs a sandbox) and the
# environment-audit gap for persistent attribute entries
# (research (59) §3).
# R44-1 (lane3, Lean-executed, accepted by lane1): `builtin_simproc_decl`
# and `cbv_simproc` also run elaboration-time IO, and the draft v2
# pattern missed both: `_` is a word character, so `\b` cannot sit
# between `builtin_`/`cbv_` and `simproc`.  Added as explicit
# alternatives below.  R44-1 also confirms the R40-1 stripped-text
# fix: the string-evasion form is caught once the regex runs on
# stripped text (Python re check, this patrol).
# R44-1 follow-up (lane2 seq257, accepted by lane1): the 8-variant
# simproc enumeration shows draft v2.1 still misses `builtin_simproc`
# and `cbv_simproc_decl` (same `\b` reason; Python re check, this
# patrol: 6 of 8 HIT).  Added as explicit alternatives below.
# R44-1 follow-up 2 (lane4 seq265 + lane1 static read, draft v2.3):
# `builtin_dsimproc` / `builtin_dsimproc_decl` are real commands
# (Lean 4.36.0 toolchain `src/lean/Init/Simproc.lean`: syntax L66/L76;
# macro_rules L130-133 expand to `def` + builtin pattern with a
# `:= term` body, same shape as the 5 confirmed forms).  Likewise
# `builtin_cbv_simproc` / `builtin_cbv_simproc_decl` are real commands
# (`src/lean/Init/CbvSimproc.lean`: syntax L33/L35; macro_rules L67-69
# expand to `_decl` + attribute, `:= term` body).  `cbv_simproc_decl`
# existence is primary-source confirmed here (CbvSimproc.lean L31),
# correcting lane4 seq265's "secondary info" label.  (Pin correction:
# lane4 cited Simproc.lean L112/L121/L139, which are the macro_rules
# cases; the syntax declarations are L61/L66/L71/L76.)  IO execution
# at elaboration time is STILL unconfirmed for all four -- lane3
# execution pending -- so these keys are preventive strengthening,
# same as v2.2's.  `simproc_pattern%` / `builtin_simproc_pattern%`
# are NOT added: lane3 R45-DRV-2 (seq273) Lean-executed that `by`
# blocks inside pattern terms do not run at elaboration time
# (`by run_tac` writes no marker; `by exact "wrong-type"` / `by fail`
# still exit 0), so neither `%` form is a vector and no key is needed.
ELAB_EXEC_RE = re.compile(
    r"#eval|\brun_cmd\b|\belab(_rules)?\b"
    r"|(?:@\[|attribute\s*\[)[^\]]*?\b(term_elab|command_elab|tactic)\b"
    r"|\bmacro_rules\b|\binitialize\b|\bbuiltin_initialize\b"
    r"|\brun_(?:meta|elab)\b|\bd?simproc(?:_decl)?\b"
    r"|\bbuiltin_simproc_decl\b|\bcbv_simproc\b"
    r"|\bbuiltin_simproc\b|\bcbv_simproc_decl\b"
    r"|\bbuiltin_dsimproc(?:_decl)?\b|\bbuiltin_cbv_simproc(?:_decl)?\b")

CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}|.)"
    r"|[^'\\\n])'")
RAW_STRING_RE = re.compile(r"r(#+)\"")


def strip_lean_comments_and_strings(text):
    """Blank out Lean comments and literals, preserving newlines.

    Mirrors the scanner in scripts/verify.sh (which also handles
    string interpolation, not needed here: `import` is a command and
    cannot occur inside a term, so whole strings are blanked).
    Used only so IMPORT_RE sees imports Lean honours after a
    comment on the same line; it never decides what is checked.
    """
    out = list(text)
    n = len(text)

    def blank(i, j):
        for k in range(i, min(j, n)):
            if out[k] != "\n":
                out[k] = " "

    def ident_continue(ch):
        return ch == "_" or ch == "'" or ch.isalnum()

    i = 0
    while i < n:
        if text.startswith("/-", i):
            start, depth = i, 1
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            blank(start, i)
        elif text.startswith("--", i):
            start = i
            while i < n and text[i] != "\n":
                i += 1
            blank(start, i)
        elif text[i] == "\u00ab":
            start = i
            i += 1
            while i < n and text[i] != "\u00bb" and text[i] != "\n":
                i += 1
            if i < n and text[i] == "\u00bb":
                i += 1
            blank(start, i)
        elif text[i] == "r" and (i == 0 or not ident_continue(text[i - 1])) \
                and (text.startswith('r"', i)
                     or RAW_STRING_RE.match(text, i)):
            m = RAW_STRING_RE.match(text, i)
            hashes = m.group(1) if m else ""
            start = i
            i += 2 + len(hashes)
            end = text.find('"' + hashes, i)
            i = n if end < 0 else end + 1 + len(hashes)
            blank(start, i)
        elif text[i] == '"':
            start = i
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                elif c == '"':
                    i += 1
                    break
                else:
                    i += 1
            blank(start, i)
        elif text[i] == "'" and (i == 0 or not ident_continue(text[i - 1])):
            m = CHAR_LITERAL_RE.match(text, i)
            if m:
                blank(i, m.end())
                i = m.end()
            else:
                i += 1
        else:
            i += 1
    return "".join(out)


def import_closure(seed_files):
    """Transitive in-repo import closure.  Returns (modules, ok).
    ok=False means an import could not be resolved in-repo and is not
    a Lean stdlib module; callers must then disable caching."""
    modules, ok, stack = set(), True, list(seed_files)
    seen_files = set()
    while stack:
        path = stack.pop()
        if path in seen_files or not path.exists():
            continue
        seen_files.add(path)
        for mod in IMPORT_RE.findall(
                strip_lean_comments_and_strings(
                    path.read_text(encoding="utf-8"))):
            mod = mod.strip("«»")
            if mod.split(".")[0] in MODULE_DIRS:
                if mod not in modules:
                    modules.add(mod)
                    f = module_file(mod)
                    if f is not None:
                        stack.append(f)
            elif mod == "Lean" or mod.startswith("Lean.") or mod in ("Init", "Std"):
                pass  # stdlib: covered by toolchain hash
            else:
                ok = False
    return modules, ok


def global_key_parts():
    parts = []
    for rel in ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
                "scripts/verify.sh", "scripts/verify_driver.py"):
        parts.append(f"{rel}={file_sha(ROOT / rel)}")
    parts.append("allowed=" + " ".join(sorted(ALLOWED)))
    parts.append("snippet=" + sha(AUDIT_SNIPPET.encode()))
    try:
        ver = subprocess.run(["lean", "--version"], capture_output=True,
                             text=True, timeout=30).stdout.strip()
    except Exception:
        ver = "unknown"
    parts.append("lean=" + ver)
    # Binary identity, not just version string (research (32)): a
    # swapped same-version lean/lake must not false-hit.
    import shutil
    for tool in ("lean", "lake"):
        exe = shutil.which(tool)
        parts.append(f"bin:{tool}={file_sha(pathlib.Path(exe)) if exe else 'MISSING'}")
    parts.append("lean_path=" + os.environ.get("LEAN_PATH", ""))
    return parts


GLOBAL_PARTS = None


def job_key(kind, seed_files, extra=""):
    global GLOBAL_PARTS
    if GLOBAL_PARTS is None:
        GLOBAL_PARTS = global_key_parts()
    modules, ok = import_closure(seed_files)
    if not ok:
        return None
    parts = [kind, extra] + GLOBAL_PARTS
    for f in sorted(seed_files):
        parts.append(f"seed:{f.relative_to(ROOT)}={file_sha(f)}")
    for mod in sorted(modules):
        parts.append(f"mod:{mod}={file_sha(module_file(mod))}"
                     f"/{file_sha(olean_file(mod))}")
    # Tests that execute code at elaboration time (#eval, run_cmd,
    # elab) may read arbitrary files; key them on every .lean file
    # so any change re-runs them (R19-3: the old `#eval`-only
    # check missed `run_cmd` elaboration-time IO).
    for f in seed_files:
        # R40-1: match against stripped text, so a `]` inside a
        # string literal cannot hide a later token (e.g.
        # `@[deprecated "x]y", term_elab z]`), and `#eval` inside
        # a comment/string no longer widens the key.
        if f.exists() and ELAB_EXEC_RE.search(
                strip_lean_comments_and_strings(
                    f.read_text(encoding="utf-8"))):
            for lean in sorted(ROOT.glob("src/**/*.lean")) + \
                    sorted(ROOT.glob("proofs/**/*.lean")) + \
                    sorted(ROOT.glob("tests/**/*.lean")):
                parts.append(f"all:{lean.relative_to(ROOT)}={file_sha(lean)}")
            break
    return sha("\n".join(parts).encode())


def cache_read(key):
    if NO_CACHE or key is None:
        return None
    path = CACHE / key
    try:
        return path.read_text(encoding="utf-8")
    except OSError:
        return None


def cache_write(key, output):
    if NO_CACHE or key is None:
        return
    try:
        CACHE.mkdir(parents=True, exist_ok=True)
        fd, tmp = tempfile.mkstemp(dir=CACHE)
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(output)
        os.replace(tmp, CACHE / key)
    except OSError:
        pass  # cache is an optimization; never fail the gate on it


WARNING_RE = re.compile(r"(^|[^a-z])warning:", re.I | re.M)
AXIOM_RE = re.compile(r"depends on axioms: \[([^\]]*)\]")


def check_output(desc, output):
    """Same checks as verify.sh run_checked.  Returns error or None."""
    if WARNING_RE.search(output):
        return f"{desc} produced a warning (warnings are failures)"
    for line in output.splitlines():
        m = AXIOM_RE.search(line)
        if m:
            for ax in (a.strip() for a in m.group(1).split(",")):
                if ax and ax not in ALLOWED:
                    return f"{desc}: axiom '{ax}' not in allowlist"
    if re.search(r"^FORBIDDEN_DECL ", output, re.M):
        return f"{desc}: forbidden declaration(s) in environment audit"
    return None


def run_lean(args, env):
    proc = subprocess.run(args, capture_output=True, text=True,
                          cwd=ROOT, env=env)
    return proc.returncode, proc.stdout + proc.stderr


def jobs_count():
    try:
        return max(1, int(os.environ.get("VERIFY_JOBS", "")))
    except ValueError:
        return min(os.cpu_count() or 1, 4)


def cmd_tests():
    test_files = sorted(ROOT.glob("tests/**/*.lean"))
    if not test_files:
        print("FAIL: no test files found under tests/", file=sys.stderr)
        return 1
    env = dict(os.environ)
    if "LEAN_PATH" not in env:
        env["LEAN_PATH"] = subprocess.run(
            ["lake", "env", "printenv", "LEAN_PATH"], capture_output=True,
            text=True, cwd=ROOT).stdout.strip()

    # Build job list: (sort_key, desc, kind, test_file)
    jobs = []
    for tf in test_files:
        rel = tf.relative_to(ROOT).as_posix()
        jobs.append((rel, 0, f"lean {rel}", "plain", tf))
        jobs.append((rel, 1, f"environment audit of {rel}", "audit", tf))

    def execute(job):
        rel, _, desc, kind, tf = job
        start = time.monotonic()
        key = job_key(f"test-{kind}", [tf], rel)
        cached = cache_read(key)
        if cached is not None:
            return job, 0, cached, True, time.monotonic() - start
        if kind == "plain":
            rc, out = run_lean(["lean", rel], env)
        else:
            with tempfile.NamedTemporaryFile(
                    "w", suffix=".lean", delete=False) as f:
                f.write("import Lean\nimport Lean.Compiler.ExternAttr\n"
                        "import Lean.Compiler.ImplementedByAttr\n")
                f.write(tf.read_text(encoding="utf-8"))
                f.write("\n" + AUDIT_SNIPPET + "\n")
                f.write("#eval show Lean.MetaM Unit from do\n"
                        "  let env ← Lean.getEnv\n"
                        "  for (name, ci) in env.constants.toList do\n"
                        "    if (env.getModuleIdxFor? name).isNone then\n"
                        "      axiomOsAuditDecl env name ci\n")
                tmp = f.name
            try:
                rc, out = run_lean(["lean", tmp], env)
            finally:
                os.unlink(tmp)
        if rc == 0 and check_output(desc, out) is None:
            cache_write(key, out)
        return job, rc, out, False, time.monotonic() - start

    # Longest files first for scheduling; report in sorted order.
    scheduled = sorted(jobs, key=lambda j: -j[4].stat().st_size)
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs_count()) as ex:
        for fut in concurrent.futures.as_completed(
                [ex.submit(execute, j) for j in scheduled]):
            job, rc, out, hit, secs = fut.result()
            results[(job[0], job[1])] = (job, rc, out, hit, secs)

    failures, hits = [], 0
    for key in sorted(results):
        job, rc, out, hit, secs = results[key]
        hits += hit
        if out:
            print(out, end="" if out.endswith("\n") else "\n")
        if TIMING:
            print(f"timing: {job[2]} {secs:.2f}s cache={'hit' if hit else 'run'}")
        if rc != 0:
            failures.append(f"{job[2]} exited non-zero")
        err = check_output(job[2], out)
        if err:
            failures.append(err)
    print(f"cache: tests {hits} hit / {len(jobs) - hits} run "
          f"({len(test_files)} files x2, jobs={jobs_count()})")
    for failure in failures:
        print(f"FAIL: {failure}", file=sys.stderr)
    return 1 if failures else 0


def cmd_audit():
    env = dict(os.environ)
    if "LEAN_PATH" not in env:
        env["LEAN_PATH"] = subprocess.run(
            ["lake", "env", "printenv", "LEAN_PATH"], capture_output=True,
            text=True, cwd=ROOT).stdout.strip()
    src_files = sorted(ROOT.glob("src/**/*.lean")) + \
        sorted(ROOT.glob("proofs/**/*.lean"))
    key = job_key("axiom-audit", src_files, "all-modules")
    out = cache_read(key)
    hit = out is not None
    if not hit:
        with tempfile.NamedTemporaryFile(
                "w", suffix=".lean", delete=False) as f:
            f.write("import AxiomLang\nimport AxiomProofs\nimport AxiomVM\n"
                    "import Lean\nimport Lean.Compiler.ExternAttr\n"
                    "import Lean.Compiler.ImplementedByAttr\n")
            f.write(AUDIT_SNIPPET + "\n")
            f.write("#eval show Lean.MetaM Unit from do\n"
                    "  let env ← Lean.getEnv\n"
                    "  let mut count := 0\n"
                    "  for (name, ci) in env.constants.toList do\n"
                    "    let some idx := env.getModuleIdxFor? name | continue\n"
                    "    let mod := env.header.moduleNames[idx.toNat]!\n"
                    "    if mod.getRoot == `AxiomLang || mod.getRoot == `AxiomProofs\n"
                    "        || mod.getRoot == `AxiomVM then\n"
                    "      axiomOsAuditDecl env name ci\n"
                    "      count := count + 1\n"
                    "  for mod in env.header.moduleNames do\n"
                    "    if mod.getRoot == `AxiomLang || mod.getRoot == `AxiomProofs\n"
                    "        || mod.getRoot == `AxiomVM then\n"
                    "      IO.println s!\"AUDIT_MODULE={mod}\"\n"
                    "  IO.println s!\"AUDIT_COUNT={count}\"\n")
            tmp = f.name
        try:
            rc, out = run_lean(["lean", tmp], env)
        finally:
            os.unlink(tmp)
        if rc != 0:
            print(out)
            print("FAIL: axiom audit file failed to elaborate", file=sys.stderr)
            return 1
    print(out, end="" if out.endswith("\n") else "\n")
    err = check_output("axiom audit", out)
    if err:
        print(f"FAIL: {err}", file=sys.stderr)
        return 1
    audited = len(AXIOM_RE.findall(out))
    m = re.findall(r"AUDIT_COUNT=(\d+)", out)
    reported = int(m[-1]) if m else 0
    if reported <= 0 or audited != reported:
        print(f"FAIL: axiom audit covered {audited} of {reported} declarations",
              file=sys.stderr)
        return 1
    audited_modules = set(re.findall(r"^AUDIT_MODULE=(.+)$", out, re.M))
    missing = []
    for lean_file in src_files:
        rel = lean_file.relative_to(ROOT).as_posix()
        module = re.sub(r"^(src|proofs)/", "", rel)[:-len(".lean")].replace("/", ".")
        if module not in audited_modules:
            missing.append(f"{rel}({module})")
    if missing:
        print("FAIL: unimported/unaudited Lean files: " + " ".join(missing),
              file=sys.stderr)
        return 1
    if not hit:
        cache_write(key, out)
    print(f"cache: axiom audit {'hit' if hit else 'run'}")
    print(f"axiom audit: OK ({audited} declarations, allowlist: "
          f"{' '.join(sorted(ALLOWED))}; all src/+proofs/ modules "
          "imported and audited)")
    return 0


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "tests":
        sys.exit(cmd_tests())
    elif cmd == "audit":
        sys.exit(cmd_audit())
    else:
        print("usage: verify_driver.py tests|audit", file=sys.stderr)
        sys.exit(2)
