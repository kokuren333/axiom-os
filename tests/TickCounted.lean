import AxiomVM.TickCounted

/-! Lane 5 tests: one `execPartial` per budgeted tick (thread 11 seq 66). -/

open AxiomVM AxiomVM.Kernel

def tcProc (pid : Nat) (code : List Instr) : Process :=
  { pid, code, env := [], stack := [], caps := [], maxStack := 4 }

-- the two-process case from seq 66: quantum 2, a 3-instruction head, then a 1-instruction process
def tcSt : KernelState :=
  { ready := [tcProc 1 [.pushInt 1, .pushInt 2, .add], tcProc 2 [.pushInt 5]],
    finished := [], trapped := [], boxes := [] }

-- budget 2, one tick: 2 spent, head suspended to the back
example : (runBudgetCounted 2 1 2 tcSt).2 = 2 := rfl
example : (runBudgetCounted 2 1 2 tcSt).1.ready.map Process.pid = [2, 1] := rfl
-- five tick slots, budget 2: same result
example : (runBudgetCounted 2 5 2 tcSt).2 = 2 := rfl
example : (runBudgetCounted 2 5 2 tcSt).1.ready.map Process.pid = [2, 1] := rfl
-- resuming with the remaining budget 0 spends nothing and changes nothing
example : runBudgetCounted 2 5 0 (runBudgetCounted 2 1 2 tcSt).1
    = ((runBudgetCounted 2 1 2 tcSt).1, 0) := rfl
-- enough budget finishes both
example : (runBudgetCounted 2 5 10 tcSt).2 = 4 := rfl
example : (runBudgetCounted 2 5 10 tcSt).1.finished.map Prod.fst = [1, 2] := rfl
-- and the result is the old loop's, concretely and in general
example : runBudgetCounted 2 5 10 tcSt = runBudget 2 5 10 tcSt := rfl
example (q t b : Nat) (st : KernelState) : runBudgetCounted q t b st = runBudget q t b st :=
  runBudgetCounted_eq q t b st
example (q : Nat) (st : KernelState) : tickCounted q st = (tick q st, tickUsed q st) :=
  tickCounted_eq q st
-- an empty queue spends nothing
example : tickCounted 3 { tcSt with ready := [] } = ({ tcSt with ready := [] }, 0) := rfl
