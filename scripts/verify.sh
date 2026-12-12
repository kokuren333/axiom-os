#!/usr/bin/env bash
# AxiomOS verification gate.
#
# Enforces the absolute conditions mechanically (see AGENTS.md):
#   1. No sorry/admit/axiom/native_decide/unsafe/partial/
#      @[implemented_by]/@[extern] anywhere in Lean sources
#      (comments and string literals excluded).
#   2. `lake build` must succeed with no warnings at all
#      (a sorry warning therefore fails the gate).
#   3. Every test file under tests/ must run clean (no warnings).
#   4. Every theorem/lemma/def in src/ and proofs/ is axiom-audited
#      via `#print axioms`; the only allowed axioms are the ones
#      actually needed today: propext, Quot.sound, and
#      Classical.choice (needed by Lane 2 VM proofs, commit 1d746c0).
#      Adding an axiom to the allowlist requires a stated reason.
#
# Lane 3 reproduced a bypass of the previous version of this script
# (sorry/axiom slipped through, exit 0); see spec/ANTITHESIS.md §A.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."

ALLOWED_AXIOMS="propext Quot.sound Classical.choice"
FORBIDDEN='sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|sorryAx'

fail() { echo "FAIL: $*" >&2; exit 1; }

# --- 1. Forbidden-token scan over every .lean file (except .lake) ---
python3 - "$FORBIDDEN" <<'PYEOF'
import os, re, sys

forbidden = re.compile(r'\b(?:' + sys.argv[1] + r')\b')

def strip_comments_and_strings(text):
    """Blank out Lean comments (nested /- -/ and --) and string
    literals, preserving newlines so line numbers stay accurate."""
    out = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            depth = 1
            i += 2
            while i < n and depth:
                if text.startswith('/-', i):
                    depth += 1; i += 2
                elif text.startswith('-/', i):
                    depth -= 1; i += 2
                else:
                    out.append('\n' if text[i] == '\n' else ' ')
                    i += 1
            out.append('  ')
        elif text.startswith('--', i):
            while i < n and text[i] != '\n':
                out.append(' '); i += 1
        elif text[i] == '"':
            out.append(' '); i += 1
            while i < n and text[i] != '"':
                if text[i] == '\\' and i + 1 < n:
                    out.append('  '); i += 2
                else:
                    out.append('\n' if text[i] == '\n' else ' ')
                    i += 1
            if i < n:
                out.append(' '); i += 1
        else:
            out.append(text[i]); i += 1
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
      "partial/implemented_by/extern/sorryAx in code)")
PYEOF

# --- helpers: run a command, echo output, fail on error or warning ---
# Also mechanically check any `#print axioms` lines in the output
# against the allowlist.
check_axiom_lines() {
  # Text arrives via environment: stdin is the heredoc program itself.
  CHECK_TEXT="$1" python3 - "$ALLOWED_AXIOMS" <<'PYEOF'
import os, re, sys
allowed = set(sys.argv[1].split())
bad = []
for line in os.environ["CHECK_TEXT"].splitlines():
    m = re.search(r"depends on axioms: \[([^\]]*)\]", line)
    if m:
        for ax in (a.strip() for a in m.group(1).split(',')):
            if ax and ax not in allowed:
                bad.append(f"{line.strip()}  <-- axiom '{ax}' not in allowlist")
if bad:
    print('\n'.join(bad), file=sys.stderr)
    sys.exit(1)
PYEOF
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
}

# --- 2. Build (warnings are failures) ---
run_checked "lake build" lake build AxiomLang AxiomProofs AxiomVM

# --- 3. Every test file under tests/ ---
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
found_test=0
while IFS= read -r test_file; do
  found_test=1
  run_checked "lean $test_file" lean "$test_file"
done < <(find tests -name '*.lean' | sort)
[ "$found_test" = 1 ] || fail "no test files found under tests/"

# --- 4. Axiom audit of every theorem/lemma/def in src/ and proofs/ ---
audit_file="$(mktemp --suffix=.lean)"
trap 'rm -f "$audit_file"' EXIT
expected_count="$(python3 - "$audit_file" <<'PYEOF'
import os, re, sys

decl_re = re.compile(r'^(?:theorem|lemma|def)\s+([^\s({:\[]+)')
ns_re = re.compile(r'^namespace\s+(\S+)')
end_re = re.compile(r'^end(?:\s+(\S+))?\s*$')

names = []
for base in ('src', 'proofs'):
    for root, dirs, files in os.walk(base):
        for name in sorted(files):
            if not name.endswith('.lean'):
                continue
            stack = []
            with open(os.path.join(root, name), encoding='utf-8') as f:
                for line in f:
                    m = ns_re.match(line)
                    if m:
                        stack.append(m.group(1)); continue
                    m = end_re.match(line)
                    if m and stack:
                        stack.pop(); continue
                    m = decl_re.match(line)
                    if m:
                        decl = m.group(1)
                        if stack and not decl.startswith(stack[-1] + '.'):
                            decl = '.'.join(stack + [decl])
                        names.append(decl)

with open(sys.argv[1], 'w', encoding='utf-8') as f:
    f.write("import AxiomLang\nimport AxiomProofs\nimport AxiomVM\n")
    for decl in names:
        f.write(f"#print axioms {decl}\n")
print(len(names))
PYEOF
)"
[ "$expected_count" -gt 0 ] || fail "axiom audit found no declarations"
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
audited_count="$(grep -cE "does not depend on any axioms|depends on axioms:" <<<"$audit_out" || true)"
[ "$audited_count" = "$expected_count" ] \
  || fail "axiom audit covered $audited_count of $expected_count declarations"
echo "axiom audit: OK ($audited_count declarations, allowlist: $ALLOWED_AXIOMS)"

echo "verify: OK"
