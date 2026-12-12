#!/usr/bin/env python3
"""Generate spec/STATUS.json from lane-owned fragments in spec/status/.

STATUS.json was the top merge-conflict source (52 touches in the last
120 commits) because every lane appended to the same file.  The source
of truth is now the fragments; STATUS.json is a generated compatibility
layer for existing references.  Edit fragments, then run this script.
`--check` fails if STATUS.json differs from the generated output
(hand-edit detection), and is run by scripts/verify.sh.

Fragments:
  meta.json          {milestone, lean_toolchain}
  verified-*.json    list of {claim, theorem, axioms, _order?}
                     (_order preserves the historical interleaving of
                     lang/vm entries; new entries may omit it and sort
                     after ordered ones by claim)
  unverified.json    list of strings
  assumptions.json   list of strings
  verification.json  {command, last_run, result}
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
FRAG = ROOT / "spec" / "status"
OUT = ROOT / "spec" / "STATUS.json"


def load(name):
    return json.loads((FRAG / name).read_text(encoding="utf-8"))


def generate() -> str:
    meta = load("meta.json")
    verified = []
    for path in sorted(FRAG.glob("verified-*.json")):
        for entry in json.loads(path.read_text(encoding="utf-8")):
            entry = dict(entry)
            order = entry.pop("_order", None)
            verified.append((order, entry))
    # Ordered entries keep historical order; unordered (new) entries go
    # last, sorted by claim for determinism.
    verified.sort(key=lambda p: (p[0] is None, p[0] or 0, p[1]["claim"]))
    doc = {
        "milestone": meta["milestone"],
        "lean_toolchain": meta["lean_toolchain"],
        "verified": [e for _, e in verified],
        "unverified": load("unverified.json"),
        "assumptions": load("assumptions.json"),
        "verification": load("verification.json"),
    }
    return json.dumps(doc, ensure_ascii=False, indent=2) + "\n"


def main() -> int:
    generated = generate()
    if "--check" in sys.argv[1:]:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if current != generated:
            print("FAIL: spec/STATUS.json is stale or hand-edited; "
                  "edit spec/status/*.json and run scripts/gen_status.py",
                  file=sys.stderr)
            return 1
        print("status: OK (spec/STATUS.json matches spec/status/ fragments)")
        return 0
    OUT.write_text(generated, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
