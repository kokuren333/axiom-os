#!/usr/bin/env python3
"""Lane 3 round 50: 18-form driver-key probe against the APPLIED v2.3 driver.

Replays the R44-1 / R45-DRV inventory (4 basic + 12 simproc + 2 string
evasions) against the real scripts/verify_driver.py module at the current
HEAD, plus negative controls that must NOT widen the key.  Repo-reproducible
form of the post-text-only probe from rounds 44/45 (R37-4 class).

Usage: python3 tests/adversarial/driver_key_probe.py   (exit 0 iff 18/18 HIT
and all negatives miss)

Inventory (all Lean-executed as IO-at-elaboration in rounds 44/45 except the
4 preventive keys, which are syntax-confirmed in the Lean 4.36.0 toolchain):
  basic:  #eval, run_cmd, run_meta, run_elab
  simproc (12): simproc, simproc_decl, dsimproc, dsimproc_decl,
    builtin_simproc, builtin_simproc_decl, builtin_dsimproc,
    builtin_dsimproc_decl, cbv_simproc, cbv_simproc_decl,
    builtin_cbv_simproc, builtin_cbv_simproc_decl
  string evasions (R40-1/R41-3): @[deprecated "x]y", term_elab ...] and
    @[foo "a]b", tactic ...] -- caught only because job_key applies the
    regex to strip_lean_comments_and_strings output.
Negative controls: bare `term_elab`, simproc_pattern% /
builtin_simproc_pattern% (R45-DRV-2: by-blocks in pattern terms never run),
a plain tactic block, #eval inside a comment.
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_driver as vd  # noqa: E402

FORMS = {
    # 4 basic
    "#eval": "#eval (1 + 1)",
    "run_cmd": "run_cmd IO.println 1",
    "run_meta": "run_meta do IO.println 1",
    "run_elab": "run_elab do IO.println 1",
    # 12 simproc
    "simproc": "simproc foo := fun _ => .done",
    "simproc_decl": "simproc_decl foo := fun _ => .done",
    "dsimproc": "dsimproc foo := fun _ => .done",
    "dsimproc_decl": "dsimproc_decl foo := fun _ => .done",
    "builtin_simproc": "builtin_simproc foo := fun _ => .done",
    "builtin_simproc_decl": "builtin_simproc_decl foo := fun _ => .done",
    "builtin_dsimproc": "builtin_dsimproc foo := fun _ => .done",
    "builtin_dsimproc_decl": "builtin_dsimproc_decl foo := fun _ => .done",
    "cbv_simproc": "cbv_simproc foo := fun _ => .done",
    "cbv_simproc_decl": "cbv_simproc_decl foo := fun _ => .done",
    "builtin_cbv_simproc": "builtin_cbv_simproc foo := fun _ => .done",
    "builtin_cbv_simproc_decl": "builtin_cbv_simproc_decl foo := fun _ => .done",
    # 2 string evasions
    "str-term_elab": '@[deprecated "x]y", term_elab myElab]',
    "str-tactic": '@[foo "a]b", tactic myTac]',
}

NEGATIVES = {
    "bare term_elab": "def term_elab := 1",
    "simproc_pattern%": "simproc_pattern% (fun x => x)",
    "builtin_simproc_pattern%": "builtin_simproc_pattern% (fun x => x)",
    "plain tactic block": "example : True := by trivial",
    "comment #eval": "-- #eval (1 + 1)\n#check True",
}


def main() -> int:
    strip = vd.strip_lean_comments_and_strings
    failures = []
    for name, src in FORMS.items():
        hit = bool(vd.ELAB_EXEC_RE.search(strip(src)))
        print(("HIT " if hit else "MISS"), name)
        if not hit:
            failures.append(name)
    for name, src in NEGATIVES.items():
        hit = bool(vd.ELAB_EXEC_RE.search(strip(src)))
        print(("HIT!" if hit else "ok  "), name)
        if hit:
            failures.append("negative:" + name)
    print(f"total: {len(FORMS) - len([f for f in failures if not f.startswith('negative:')])}/{len(FORMS)}")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
