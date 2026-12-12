import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM

/-! Lane 2 round 66: R64-3 resume-entry shape guard, executed
    through the one entry (`resumeHistoryCheck`).

    Lane 3 round 64 (R64-3, `tests/adversarial/InitialHistoryContrastAttack.lean`)
    shows the suspension-count determination breaks for an externally
    supplied initial history: a history carrying a leading `.done` /
    `.trapped` entry is read differently by an admissible kind policy
    at suspension count 0. Lane 1's addendum (142db8a) records that no
    shipped function took a `List Partial`, so no resume entry
    existed that could enforce the shape.

    This file pins the VM-level guard added in
    `src/AxiomVM/SessionEntry.lean` (`ResumeVerdict`,
    `historyDecisionShaped`, `resumeHistoryCheck`):

    * the R64-3 contrast pair -- `[.done]` vs `[.trapped]` at
      suspension count 0 -- is refused at the entry, both sides;
    * a `.done` / `.trapped` entry anywhere in the history (not
      just leading) is refused;
    * a history of suspensions only, and the empty history, are
      accepted.

    Scope, stated not hidden: this is the shape check at the entry
    only. The ObsK-level determination theorems stay lane 1's, and
    no resume path consumes this guard yet -- restoring code + stack
    from a saved continuation is still unmodelled. No verifier or
    trust-boundary change. No new axiom: `#print axioms` for the
    theorems below is `[propext, Quot.sound]` (checked in this
    round; both are in the gate allowlist).
    -/

open AxiomVM AxiomVM.Kernel

/-- The R64-3 contrast pair, refused at the entry: a one-entry
    history holding a finished (`.done`) outcome cannot resume. -/
example : resumeHistoryCheck [.done [.int 7] 13] = .refusedBadHistory := by
  decide

/-- The other half of the R64-3 contrast pair: a one-entry history
    holding a trapped outcome cannot resume either. -/
example : resumeHistoryCheck [.trapped .typeMismatch 1]
    = .refusedBadHistory := by
  decide

/-- A terminal entry later in the history is refused too: the guard
    scans the whole history, not just its head. -/
example : resumeHistoryCheck
    [.suspended [] [] 1, .suspended [] [.int 2] 3, .done [.int 10] 7]
      = .refusedBadHistory := by
  decide

example : resumeHistoryCheck
    [.suspended [] [] 1, .trapped .stackUnderflow 2]
      = .refusedBadHistory := by
  decide

/-- A history of suspensions only is accepted. -/
example : resumeHistoryCheck
    [.suspended [] [] 1, .suspended [] [.int 2] 3] = .accepted := by
  decide

/-- The empty history (a fresh session) is accepted. -/
example : resumeHistoryCheck [] = .accepted := by
  decide

/-- The two contrast histories from lane 3 round 64, pinned as
    theorems (not just `decide` examples): at suspension count 0,
    `[.done]` and `[.trapped]` are both refused, so the kind-policy
    split between them can no longer enter through this entry. -/
theorem r64_3_done_history_refused {s : List Value} {u : Nat} :
    resumeHistoryCheck [.done s u] = .refusedBadHistory :=
  resumeHistoryCheck_refused_done_single

theorem r64_3_trapped_history_refused {t : Trap} {u : Nat} :
    resumeHistoryCheck [.trapped t u] = .refusedBadHistory :=
  resumeHistoryCheck_refused_trapped_single

/-- The guard is exact: acceptance holds iff every entry is a
    suspension. -/
theorem resume_guard_exact {hist : List Partial} :
    resumeHistoryCheck hist = .accepted ↔
      ∀ p ∈ hist, ∃ c s u, p = .suspended c s u :=
  resumeHistoryCheck_accepted_iff

#print axioms r64_3_done_history_refused
#print axioms r64_3_trapped_history_refused
#print axioms resume_guard_exact
