import AxiomVM.SessionEntry

namespace RestorePidPredicates
open AxiomVM AxiomVM.Kernel

/-- A PID cannot occur on both terminal lists in any accepted restore. -/
theorem terminalDisjoint {cfg : BootConfig} {s : KernelState}
    (h : restoreCheck cfg s = true) {pid : Nat}
    (hf : pid ∈ s.finished.map Prod.fst) :
    pid ∉ s.trapped.map Prod.fst := by
  simp only [restoreCheck, restoreCheckBase, Bool.and_eq_true, decide_eq_true_eq] at h
  have hn := h.1.1.1.1.2
  intro ht
  exact (List.nodup_append.mp hn).2.2 pid hf pid ht rfl

private def state (f t : Nat) : KernelState :=
  { artifactState [] with finished := [(f, [])], trapped := [(t, .stackOverflow)] }

example : restoreCheck bootCfg (state 2 3) = true := by decide
example : checkBoot (state 1 3) = false := by decide
example : checkBoot (state 2 1) = false := by decide
example : checkBoot (state 2 2) = true := by decide
example : restoreCheck bootCfg (state 2 2) = false := by decide
example : restoreCheck bootCfg (state (2^80) (2^80 + 1)) = true := by decide
example : restoreCheck bootCfg (state (2^80) (2^80)) = false := by decide

#print axioms terminalDisjoint
end RestorePidPredicates
