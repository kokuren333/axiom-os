import AxiomVM.TickCounted
import AxiomVM.Restore
import AxiomProofs.TickSlices
import AxiomProofs.RestoreCheck

/-! Lane 5 (thread 11 seq 146 item 3, budget-run example): what the
    run guarantees if an entry point ever moved from `runBudget` to
    `runBudgetCounted`.  Nothing here switches an entry point; that
    stays with lane 2 and Ren.

    Each `example` restates one theorem stated about `runBudget`
    (Kernel.lean, Restore.lean, TickSlices.lean, RestoreCheck.lean)
    with `runBudgetCounted` in its place, and proves it only by
    rewriting with `runBudgetCounted_eq` and applying the original.
    So every premise and conclusion carries over unchanged, and a
    future edit that breaks `runBudgetCounted_eq` or weakens one of
    the originals fails here by name. -/

open AxiomVM AxiomVM.Kernel

example (q t b : Nat) (st : KernelState) :
    (runBudgetCounted q t b st).2 ≤ b := by
  rw [runBudgetCounted_eq]; exact runBudget_spent_le_budget q t b st

example (q t b : Nat) (st : KernelState) :
    (runBudgetCounted q t b st).2 ≤ t * q := by
  rw [runBudgetCounted_eq]; exact runBudget_spent_le_ticks_mul q t b st

example {q : Nat} (hq : 1 ≤ q) (t b : Nat) (st : KernelState)
    (h : t * q ≤ b) :
    (runBudgetCounted q t b st).1 = runTicks q t st := by
  rw [runBudgetCounted_eq]; exact runBudget_state_eq_runTicks hq t b st h

example (q t : Nat) (st : KernelState) :
    runBudgetCounted q t 0 st = (st, 0) := by
  rw [runBudgetCounted_eq]; exact runBudget_zero_budget q t st

example (q t b : Nat) {st : KernelState} (h : WellFormed st) :
    WellFormed (runBudgetCounted q t b st).1 := by
  rw [runBudgetCounted_eq]; exact runBudget_wellFormed q t b h

example (q t b : Nat) {st : KernelState} (h : CapsBounded st) :
    CapsBounded (runBudgetCounted q t b st).1 := by
  rw [runBudgetCounted_eq]; exact runBudget_capsBounded q t b h

example (q t b : Nat) (st : KernelState) :
    ∃ ks, (runBudgetCounted q t b st).1 = runQuanta ks st := by
  rw [runBudgetCounted_eq]; exact runBudget_eq_runQuanta q t b st

example (q t b : Nat) {st : KernelState} (h : HistoryFresh st) :
    HistoryFresh (runBudgetCounted q t b st).1 := by
  rw [runBudgetCounted_eq]; exact historyFresh_runBudget q t b h

example {cfg : BootConfig} (q t b : Nat) {st : KernelState}
    (h : Restored cfg st) : Restored cfg (runBudgetCounted q t b st).1 := by
  rw [runBudgetCounted_eq]; exact restored_runBudget q t b h

/-- The restored entry's run is the counted run on the checked state. -/
example (q t b : Nat) (rs : RestoredState) :
    runRestored q t b rs = runBudgetCounted q t b rs.st :=
  (runBudgetCounted_eq q t b rs.st).symm
