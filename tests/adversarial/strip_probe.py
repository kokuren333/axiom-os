#!/usr/bin/env python3
"""Lane 3 round 6: reproduce the verify.sh token-stripper desync.

Extracts strip_comments_and_strings from scripts/verify.sh (the actual
gate code, not a copy) and feeds it a Lean snippet where a Char literal
'"' makes the stripper believe a string literal starts, blanking every
forbidden token until the next '"'.

Exit 0 = bypass reproduced (forbidden tokens hidden from the scan).
Exit 1 = stripper fixed / changed; update spec/ANTITHESIS.md section K.
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parents[2]
verify = (root / "scripts" / "verify.sh").read_text(encoding="utf-8")
m = re.search(r"(CHAR_LITERAL = re\.compile.*?)\nbad = \[\]", verify, re.S)
if not m:
    print("stripper not found in verify.sh (gate changed?)")
    sys.exit(1)
ns = {"re": re}
exec(m.group(1), ns)
strip = ns["strip_comments_and_strings"]

snippet = (
    "def q1 : Char := '\"'\n"
    "partial def loop : Nat -> Nat := fun n => loop (n + 1)\n"
    "axiom evil : False\n"
    "def q2 : Char := '\"'\n"
)
cleaned = strip(snippet)
hidden = [t for t in ("partial", "axiom") if t not in cleaned]
print("cleaned snippet:")
print(cleaned)
if hidden == ["partial", "axiom"]:
    print("BYPASS REPRODUCED: 'partial' and 'axiom' hidden from token scan")
    sys.exit(0)
print(f"not reproduced (hidden={hidden}); stripper may be fixed")
sys.exit(1)
