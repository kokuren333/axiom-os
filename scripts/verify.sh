#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
lake build AxiomLang AxiomProofs AxiomVM
LEAN_PATH="$(lake env printenv LEAN_PATH)" lean tests/Examples.lean
# sorry/admit as code (not in comments): crude but loud check
if grep -rnE '^\s*(sorry|admit)\b|:= sorry\b|by sorry\b' src proofs tests; then
  echo "FAIL: sorry/admit found" >&2; exit 1
fi
echo "verify: OK"
