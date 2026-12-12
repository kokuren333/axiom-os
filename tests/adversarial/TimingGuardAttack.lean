import AxiomVM.DepthCounted

/-! Lane 3 round 55 adversarial: the timing-file result guard is
    gate-blind, and the "same final value" claim is false
    (executed with Lean 4.36.0; base commit a5a8a11).

    Assignment: astra t11 seq344 (AxiomBench) item 3 -- lane 3 is to
    check, with the result guard deliberately removed, whether a
    failure is detected; a timing file passing verify.sh is not
    evidence that its `main` executed.

    R55-1 (NEW, executed, gate-coverage gap, no theorem broken):
    (a) `tests/DepthCountedTiming.lean` defines `main`; the gate
    runs `lean <file>` (plain + environment audit, see
    `scripts/verify_driver.py` `cmd_tests`), which only elaborates
    the file and never executes `main`. A scratch copy of the file
    with the guard forced to fail (`if true then ... return 1`)
    still gives `lake env lean` exit 0 with no warnings. So a
    timing file whose result guard fails passes the gate; the
    reported 84x numbers rest on out-of-gate native-binary runs
    (reproduction needs a scratch package per the file's own
    docstring), not on anything verify.sh checks.
    (b) The file's docstring claims deep and shallow have the "same
    final value". Executed: deep (pushInt 0 x4096, add x4095) ends
    at value 0, shallow (pushInt 0, then pushInt 1 + add x4095)
    ends at 4095 (both executors agree; fuel left 1809 in both).
    The file's own guard only checks exec-vs-execD agreement, so
    it passes while the docstring claim is false. astra seq344
    predicted 0 vs 4095 from reading; this file pins the
    differential at small n and the scratch run confirms it at
    N=4096.
    (c) Same class: `tests/InterruptCostTiming.lean` also guards
    inside `def main (args : ...)` (line 86), never executed by
    the gate. Its guard values are consistent (both shapes use
    pushInt 1), so no false claim there; the gate-blindness is the
    same and is not re-demonstrated here.

    The `decide` examples below pin the differential at n = 16
    (deep final 0, shallow final 15, both executors agreeing).
    N = 4096 is documented from the scratch execution, not proven
    in this file (`decide` at that size exceeds the default
    maxRecDepth; the shape is identical). -/

open AxiomVM

/-- Deep shape, copied from `tests/DepthCountedTiming.lean`: pushInt 0
    n times, then add (n - 1) times. -/
def attackDeepCode (n : Nat) : List Instr :=
  (List.replicate n (.pushInt 0)) ++ (List.replicate (n - 1) .add)

/-- Shallow shape, copied from `tests/DepthCountedTiming.lean`:
    pushInt 0 once, then (pushInt 1; add) (n - 1) times. -/
def attackShallowCode (n : Nat) : List Instr :=
  .pushInt 0 :: (List.replicate (n - 1) [.pushInt 1, .add]).flatten

-- The differential at n = 16: deep ends at 0, shallow at 15.
example : exec 5000 [] 10000 (attackDeepCode 16) [] = .cont [.int 0] 9969 := by decide
example : exec 5000 [] 10000 (attackShallowCode 16) [] = .cont [.int 15] 9969 := by decide
example : (execD 5000 [] 10000 (attackDeepCode 16) (DStack.ofList [])).toOutcome
    = .cont [.int 0] 9969 := by decide
example : (execD 5000 [] 10000 (attackShallowCode 16) (DStack.ofList [])).toOutcome
    = .cont [.int 15] 9969 := by decide

-- The two outcomes differ, so the "same final value" claim is false
-- already at n = 16 (and at N = 4096: 0 vs 4095, scratch-executed).
example : exec 5000 [] 10000 (attackDeepCode 16) [] ≠
    exec 5000 [] 10000 (attackShallowCode 16) [] := by decide
