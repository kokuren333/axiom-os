import AxiomVM.Kernel

/-!
# One evaluation per tick for the lifetime budget

`runBudget` (Kernel.lean) computes each tick's executed-instruction
count with `tickUsed q st` and the next state with `tick q st`.  Both
call `execPartial` on the same head process, so a compiled run may
evaluate the quantum twice (thread 11 seq 66; whether it actually
does, and what that costs, is not measured here).

This file adds `tickCounted`, which takes the next state and the count
from a single `execPartial` result, and `runBudgetCounted`, the budget
loop built on it.  It proves both equal the existing definitions, so
every theorem already proved about `tick`, `tickUsed` and `runBudget`
holds unchanged for them.  Nothing in Kernel.lean, the capability
model, the verifier or any trust boundary is changed; `runBudget`
stays the specified entry point.
-/

namespace AxiomVM.Kernel

/-- One tick together with the number of instructions it executed,
    both read from one `execPartial` result. -/
def tickCounted (quantum : Nat) (st : KernelState) : KernelState × Nat :=
  match st.ready with
  | [] => (st, 0)
  | p :: rest =>
      match execPartial p.maxStack p.env quantum p.code p.stack with
      | .done s u =>
          ({ st with ready := rest, finished := (p.pid, s) :: st.finished }, u)
      | .trapped t u =>
          ({ st with ready := rest, trapped := (p.pid, t) :: st.trapped }, u)
      | .suspended code s u =>
          ({ st with
              ready := rest ++ [{ p with code := code, stack := s }] }, u)

/-- `tickCounted` is exactly the pair (`tick`, `tickUsed`). -/
theorem tickCounted_eq (quantum : Nat) (st : KernelState) :
    tickCounted quantum st = (tick quantum st, tickUsed quantum st) := by
  unfold tickCounted tick tickUsed
  cases st.ready with
  | nil => rfl
  | cons p rest =>
      simp only
      cases execPartial p.maxStack p.env quantum p.code p.stack <;> rfl

/-- The lifetime-budget loop with one `execPartial` per tick. -/
def runBudgetCounted (quantum : Nat) : Nat → Nat → KernelState →
    KernelState × Nat
  | 0, _, st => (st, 0)
  | _ + 1, 0, st => (st, 0)
  | ticks + 1, budget + 1, st =>
      let t := tickCounted (min quantum (budget + 1)) st
      let r := runBudgetCounted quantum ticks (budget + 1 - t.2) t.1
      (r.1, t.2 + r.2)

/-- `runBudgetCounted` returns exactly what `runBudget` returns, final
    state and spent count, for every quantum, tick count, budget and
    state.  So `runBudget_spent_le_budget` and the other `runBudget`
    results transfer by rewriting. -/
theorem runBudgetCounted_eq (quantum : Nat) :
    ∀ (ticks budget : Nat) (st : KernelState),
    runBudgetCounted quantum ticks budget st
      = runBudget quantum ticks budget st := by
  intro ticks
  induction ticks with
  | zero => intro budget st; rfl
  | succ ticks ih =>
      intro budget st
      cases budget with
      | zero => rfl
      | succ budget =>
          simp only [runBudgetCounted, runBudget, tickCounted_eq, ih]

/-- The hard budget bound, restated for the one-evaluation loop. -/
theorem runBudgetCounted_spent_le_budget (quantum ticks budget : Nat)
    (st : KernelState) :
    (runBudgetCounted quantum ticks budget st).2 ≤ budget := by
  rw [runBudgetCounted_eq]
  exact runBudget_spent_le_budget quantum ticks budget st

end AxiomVM.Kernel
