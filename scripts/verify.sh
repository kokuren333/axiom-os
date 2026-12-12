#!/usr/bin/env bash
# AxiomOS verification gate.
#
# Enforces the absolute conditions mechanically (see AGENTS.md):
#   1. No sorry/admit/axiom/native_decide/unsafe/partial/opaque/
#      @[implemented_by]/@[extern] anywhere in Lean sources
#      (comments, string/Char literals excluded; interpolated
#      string code is still scanned).
#   2. `lake build` must succeed with no warnings at all
#      (a sorry warning therefore fails the gate).
#   3. Every test file under tests/ must run clean (no warnings)
#      and pass the same environment audit as src//proofs/ for the
#      declarations it defines itself.
#   4. Every declaration in src/ and proofs/ is axiom-audited via
#      the Lean environment; the only allowed axioms are the ones
#      actually needed today: propext, Quot.sound, and
#      Classical.choice (needed by Lane 2 VM proofs, commit 1d746c0).
#      Adding an axiom to the allowlist requires a stated reason.
#      The environment audit also rejects axiom/opaque (partial defs
#      elaborate to opaque constants), unsafe, @[extern] and
#      @[implemented_by] declarations directly, so it does not rely
#      on the text scan alone.
#
# Lane 3 reproduced bypasses of previous versions of this script
# (sorry/axiom slipped through, exit 0; later a Char literal '"'
# made the token scanner blank following code, letting partial/
# @[extern] through); see spec/ANTITHESIS.md §A and §K.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."

ALLOWED_AXIOMS="propext Quot.sound Classical.choice"
FORBIDDEN='sorry|admit|axiom|native_decide|unsafe|partial|opaque|implemented_by|extern|sorryAx'

fail() { echo "FAIL: $*" >&2; exit 1; }

# --- 1. Forbidden-token scan over every .lean file (except .lake) ---
python3 - "$FORBIDDEN" <<'PYEOF'
import os, re, sys

forbidden = re.compile(r'\b(?:' + sys.argv[1] + r')\b')

CHAR_LITERAL = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|U[0-9a-fA-F]{8}|.)"
    r"|[^'\\\n])'")
RAW_STRING = re.compile(r'r(#+)"')

def strip_comments_and_strings(text):
    """Blank out Lean comments (nested /- -/ and --), string, raw
    string and Char literals, and «quoted identifiers», preserving
    newlines so line numbers stay accurate.  Code inside string
    interpolation (s!"... {expr} ...") is NOT blanked.

    The Char-literal case matters: a scanner that treats the '"'
    in '"' as a string start blanks everything up to the next '"',
    which let partial/@[extern] definitions through (ANTITHESIS
    section K)."""
    out = list(text)
    n = len(text)

    def blank(i, j):
        for k in range(i, min(j, n)):
            if out[k] != '\n':
                out[k] = ' '

    def ident_continue(ch):
        return ch == '_' or ch == "'" or ch.isalnum()

    def scan_string(i, interpolated):
        # i points at the opening quote; returns index past the
        # closing quote (or EOF).
        blank(i, i + 1); i += 1
        while i < n:
            c = text[i]
            if c == '\\' and i + 1 < n:
                blank(i, i + 2); i += 2
            elif c == '"':
                blank(i, i + 1); return i + 1
            elif interpolated and c == '{':
                if text.startswith('{{', i):
                    blank(i, i + 2); i += 2
                else:
                    i = scan_code(i + 1, 1)
            elif interpolated and text.startswith('}}', i):
                blank(i, i + 2); i += 2
            else:
                blank(i, i + 1); i += 1
        return i

    def scan_code(i, brace_depth=0):
        # Scan code starting at i.  When brace_depth > 0 we are
        # inside a string interpolation and return just past the
        # matching '}'.
        while i < n:
            if brace_depth and text[i] == '{':
                brace_depth += 1; i += 1
            elif brace_depth and text[i] == '}':
                brace_depth -= 1; i += 1
                if brace_depth == 0:
                    return i
            elif text.startswith('/-', i):
                start, depth = i, 1
                i += 2
                while i < n and depth:
                    if text.startswith('/-', i):
                        depth += 1; i += 2
                    elif text.startswith('-/', i):
                        depth -= 1; i += 2
                    else:
                        i += 1
                blank(start, i)
            elif text.startswith('--', i):
                start = i
                while i < n and text[i] != '\n':
                    i += 1
                blank(start, i)
            elif text[i] == '«':
                start = i
                i += 1
                while i < n and text[i] != '»' and text[i] != '\n':
                    i += 1
                if i < n and text[i] == '»':
                    i += 1
                blank(start, i)
            elif text[i] == 'r' and (i == 0 or not ident_continue(text[i - 1])) \
                    and (text.startswith('r"', i) or RAW_STRING.match(text, i)):
                m = RAW_STRING.match(text, i)
                hashes = m.group(1) if m else ''
                start = i
                i += 2 + len(hashes)
                end = text.find('"' + hashes, i)
                i = n if end < 0 else end + 1 + len(hashes)
                blank(start, i)
            elif text[i] == '"':
                interpolated = i >= 2 and text[i - 1] == '!' \
                    and ident_continue(text[i - 2])
                i = scan_string(i, interpolated)
            elif text[i] == "'" and (i == 0 or not ident_continue(text[i - 1])):
                m = CHAR_LITERAL.match(text, i)
                if m:
                    blank(i, m.end()); i = m.end()
                else:
                    i += 1
            else:
                i += 1
        return i

    scan_code(0)
    return ''.join(out)

bad = []
for root, dirs, files in os.walk('.'):
    if '.lake' in dirs:
        dirs.remove('.lake')
    if '.git' in dirs:
        dirs.remove('.git')
    for name in sorted(files):
        if not name.endswith('.lean'):
            continue
        path = os.path.join(root, name)
        with open(path, encoding='utf-8') as f:
            cleaned = strip_comments_and_strings(f.read())
        # The package name «axiom-os» in lakefile.lean is not an axiom
        # declaration (a hyphen cannot appear in a Lean identifier
        # outside «…», and `axiom - os` is not matched by this).
        cleaned = re.sub(r'\baxiom-os\b', 'axiom_os', cleaned)
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            m = forbidden.search(line)
            if m:
                bad.append(f"{path}:{lineno}: forbidden token '{m.group(0)}'")
if bad:
    print('\n'.join(bad), file=sys.stderr)
    sys.exit(1)
print("token scan: OK (no sorry/admit/axiom/native_decide/unsafe/"
      "partial/opaque/implemented_by/extern/sorryAx in code)")
PYEOF

# --- helpers: run a command, echo output, fail on error or warning ---
# Also mechanically check any `#print axioms` lines in the output
# against the allowlist.
check_axiom_lines() {
  # Text arrives via a temp file: stdin is the heredoc program
  # itself, and build output outgrew the environment/argv limits
  # (exec "Argument list too long" once the audit passed ~1900
  # declarations).  Same check, larger pipe.
  local tmp
  tmp="$(mktemp)"
  printf '%s' "$1" > "$tmp"
  python3 - "$ALLOWED_AXIOMS" "$tmp" <<'PYEOF'
import re, sys
allowed = set(sys.argv[1].split())
bad = []
with open(sys.argv[2], encoding='utf-8', errors='replace') as f:
    lines = f.read().splitlines()
for line in lines:
    m = re.search(r"depends on axioms: \[([^\]]*)\]", line)
    if m:
        for ax in (a.strip() for a in m.group(1).split(',')):
            if ax and ax not in allowed:
                bad.append(f"{line.strip()}  <-- axiom '{ax}' not in allowlist")
if bad:
    print('\n'.join(bad), file=sys.stderr)
    sys.exit(1)
PYEOF
  local rc=$?
  rm -f "$tmp"
  return $rc
}

run_checked() {
  local desc="$1"; shift
  local out
  if ! out="$("$@" 2>&1)"; then
    echo "$out"
    fail "$desc exited non-zero"
  fi
  echo "$out"
  if grep -qiE '(^|[^a-z])warning:' <<<"$out"; then
    fail "$desc produced a warning (warnings are failures)"
  fi
  if ! check_axiom_lines "$out"; then
    fail "$desc: axiom outside allowlist [$ALLOWED_AXIOMS]"
  fi
  if grep -q '^FORBIDDEN_DECL ' <<<"$out"; then
    fail "$desc: forbidden declaration(s) in environment audit (see FORBIDDEN_DECL lines above)"
  fi
}

# Lean snippet shared by the tests/ and src//proofs/ environment
# audits: print axiom dependencies and flag declarations that must
# never exist in our code, whatever the source text looked like.
# partial defs elaborate to opaque constants, so opaqueInfo covers
# them; unsafe defs carry DefinitionSafety.unsafe.
AUDIT_SNIPPET="$(cat <<'LEANEOF'
def axiomOsAuditDecl (env : Lean.Environment) (name : Lean.Name)
    (ci : Lean.ConstantInfo) : Lean.MetaM Unit := do
  if ci.isAxiom then
    IO.println s!"FORBIDDEN_DECL {name} axiom"
  match ci with
  | .opaqueInfo _ => IO.println s!"FORBIDDEN_DECL {name} opaque-or-partial"
  | .defnInfo v =>
    -- Recursive definitions get a compiler-generated
    -- `<name>._unsafe_rec` auxiliary with unsafe safety; that one
    -- is exempt only when its parent declaration exists (a manual
    -- unsafe def still trips the token scan, and a partial def
    -- named `x._unsafe_rec` is opaque and flagged above).
    let generatedUnsafeRec := match name with
      | .str parent "_unsafe_rec" => (env.find? parent).isSome
      | .str (.str parent "ctorIdx") "_impl" =>
        match env.find? parent with
        | some (.inductInfo _) => true
        | _ => false
      | _ => false
    if v.safety != Lean.DefinitionSafety.safe && !generatedUnsafeRec then
      IO.println s!"FORBIDDEN_DECL {name} unsafe-or-partial-def"
  | _ => pure ()
  if Lean.isExtern env name then
    IO.println s!"FORBIDDEN_DECL {name} extern"
  -- Every inductive gets a generated `<T>.ctorIdx` with an
  -- implemented_by unsafe implementation; exempt exactly that
  -- shape (the name is taken by the generated decl, so it cannot
  -- be redefined manually for an existing inductive).
  let generatedCtorIdx := match name with
    | .str parent "ctorIdx" =>
      match env.find? parent with
      | some (.inductInfo _) => true
      | _ => false
    | _ => false
  if (Lean.Compiler.getImplementedBy? env name).isSome
      && !generatedCtorIdx then
    IO.println s!"FORBIDDEN_DECL {name} implemented_by"
  let axs ← Lean.collectAxioms name
  IO.println s!"'{name}' depends on axioms: {axs.toList}"
LEANEOF
)"

# --- 2. Build (warnings are failures) ---
run_checked "lake build" lake build AxiomLang AxiomProofs AxiomVM

# --- 3. Every test file under tests/ ---
# Each test file runs as-is, then again with an environment audit
# appended that checks every declaration the file itself defines
# (no defining module) -- an `axiom False` or partial/extern def
# hiding in tests/ must fail here even if the text scan missed it
# (Lane 3, spec/ANTITHESIS.md section K).
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
found_test=0
while IFS= read -r test_file; do
  found_test=1
  run_checked "lean $test_file" lean "$test_file"
  test_audit_file="$(mktemp --suffix=.lean)"
  {
    printf 'import Lean\nimport Lean.Compiler.ExternAttr\nimport Lean.Compiler.ImplementedByAttr\n'
    cat "$test_file"
    printf '\n%s\n' "$AUDIT_SNIPPET"
    cat <<'LEANEOF'
#eval show Lean.MetaM Unit from do
  let env ← Lean.getEnv
  for (name, ci) in env.constants.toList do
    if (env.getModuleIdxFor? name).isNone then
      axiomOsAuditDecl env name ci
LEANEOF
  } > "$test_audit_file"
  run_checked "environment audit of $test_file" lean "$test_audit_file"
  rm -f "$test_audit_file"
done < <(find tests -name '*.lean' | sort)
[ "$found_test" = 1 ] || fail "no test files found under tests/"

# --- 4. Axiom audit of every declaration in our modules ---
# Enumerate the Lean environment itself (not source text), so private,
# attribute-prefixed, instance/abbrev and macro-generated declarations
# are audited too -- a text regex over theorem/lemma/def lines missed
# those.  Only declarations whose defining module is AxiomLang,
# AxiomProofs or AxiomVM are audited.
audit_file="$(mktemp --suffix=.lean)"
trap 'rm -f "$audit_file"' EXIT
{
  cat <<'LEANEOF'
import AxiomLang
import AxiomProofs
import AxiomVM
import Lean
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
LEANEOF
  printf '%s\n' "$AUDIT_SNIPPET"
  cat <<'LEANEOF'
#eval show Lean.MetaM Unit from do
  let env ← Lean.getEnv
  let mut count := 0
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if mod.getRoot == `AxiomLang || mod.getRoot == `AxiomProofs
        || mod.getRoot == `AxiomVM then
      axiomOsAuditDecl env name ci
      count := count + 1
  for mod in env.header.moduleNames do
    if mod.getRoot == `AxiomLang || mod.getRoot == `AxiomProofs
        || mod.getRoot == `AxiomVM then
      IO.println s!"AUDIT_MODULE={mod}"
  IO.println s!"AUDIT_COUNT={count}"
LEANEOF
} > "$audit_file"
audit_out=""
if ! audit_out="$(lean "$audit_file" 2>&1)"; then
  echo "$audit_out"
  fail "axiom audit file failed to elaborate"
fi
echo "$audit_out"
if grep -qiE '(^|[^a-z])warning:' <<<"$audit_out"; then
  fail "axiom audit produced a warning"
fi
if ! check_axiom_lines "$audit_out"; then
  fail "axiom audit: axiom outside allowlist [$ALLOWED_AXIOMS]"
fi
if grep -q '^FORBIDDEN_DECL ' <<<"$audit_out"; then
  fail "axiom audit: forbidden declaration(s) in environment audit (see FORBIDDEN_DECL lines above)"
fi
audited_count="$(grep -cE "depends on axioms:" <<<"$audit_out" || true)"
reported_count="$(grep -oE 'AUDIT_COUNT=[0-9]+' <<<"$audit_out" | tail -1 | cut -d= -f2)"
[ -n "$reported_count" ] && [ "$reported_count" -gt 0 ] \
  || fail "axiom audit found no declarations"
[ "$audited_count" = "$reported_count" ] \
  || fail "axiom audit covered $audited_count of $reported_count declarations"
# Every .lean file under src/ and proofs/ must be an imported module,
# otherwise it is an unaudited time bomb that activates when someone
# adds one import line (Lane 3, spec/ANTITHESIS.md F).
missing_modules=""
while IFS= read -r lean_file; do
  module_name="$(echo "$lean_file" | sed -E 's#^(src|proofs)/##; s#\.lean$##; s#/#.#g')"
  grep -qx "AUDIT_MODULE=$module_name" <<<"$audit_out" \
    || missing_modules="$missing_modules $lean_file($module_name)"
done < <(find src proofs -name '*.lean' | sort)
[ -z "$missing_modules" ] \
  || fail "unimported/unaudited Lean files:$missing_modules"
echo "axiom audit: OK ($audited_count declarations, allowlist: $ALLOWED_AXIOMS; all src/+proofs/ modules imported and audited)"

echo "verify: OK"
