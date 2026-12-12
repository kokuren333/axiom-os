import AxiomVM.DepthCounted
import AxiomVM.Kernel

/-!
# Depth-keeping suspension for the depth-counted candidate (astra t11 seq 213)

`AxiomVM.DepthCounted` (lane 2, 1f50e75) proves `execD` equal to
`exec`, but it does not cover `execPartial`, the tick / suspend path.
astra seq 213 counted what happens if that gap is closed naively, by
calling `DStack.ofList` at the start of every tick: rebuilding the
depth walks the whole stack, and on the deep program (push N, add
N-1, single process) the element visits summed over all tick starts
are `N^2 - 1` at quantum 1 (16,777,215 for N = 4096).

This module is the proof side of the alternative named there:

- `execPartialD` is `execPartial` over a counted stack.  On
  suspension it returns the counted stack itself, so the next quantum
  can resume from it without recomputing the depth.
- `execPartialD_toPartial`: on every well-formed starting stack, the
  candidate returns exactly what `execPartial` returns (done /
  suspended / trapped, remaining code, value list, instructions
  used), for every fuel including 0.
- `execPartialD_suspended_wf` / `execPartialD_done_wf`: the counted
  stack handed back on suspension (or completion) is again
  well-formed, so resuming from it is covered by the same theorem.
  Chaining the two gives `execPartialD_resume`: any number of
  suspend / resume rounds over the kept stack agree with the list
  path, with no `ofList` between quanta.
- `ofList` stays the only way to enter from outside (external
  restore).  A depth that was saved and not re-checked is NOT
  trusted: every theorem assumes `WF`, and
  `tests/DepthPartialSuspend.lean` pins a concrete stale-depth stack
  on which the candidate accepts a push that `execPartial` rejects.

Nothing here changes `execPartial`, `tick`, the kernel queues, the
capability model, the verifier, or any trust boundary.  Whether the
kernel switches to this path stays a separate decision (seq 213:
measure first, lane 6; implementation, lane 2).
-/

namespace AxiomVM

open AxiomVM.Kernel (Partial execPartial)

/-- Outcome of a bounded quantum over a counted stack, mirroring
    `Partial`. -/
inductive PartialD where
  | done (stack : DStack) (used : Nat)
  | suspended (code : List Instr) (stack : DStack) (used : Nat)
  | trapped (t : Trap) (used : Nat)
deriving Repr

/-- Forget the cached depth, back to a plain `Partial`. -/
def PartialD.toPartial : PartialD → Partial
  | .done d u => .done d.vals u
  | .suspended c d u => .suspended c d.vals u
  | .trapped t u => .trapped t u

/-- Run at most `fuel` instructions over a counted stack, keeping the
    remaining code and the counted stack on suspension.  Mirrors
    `execPartial` clause for clause. -/
def execPartialD (maxStack : Nat) (env : List Value) :
    Nat → List Instr → DStack → PartialD
  | _, [], d => .done d 0
  | 0, code@(_ :: _), d => .suspended code d 0
  | fuel + 1, i :: code, d =>
      match stepD maxStack env i d with
      | .error t => .trapped t 1
      | .ok d' =>
          match execPartialD maxStack env fuel code d' with
          | .done d'' u => .done d'' (u + 1)
          | .suspended c d'' u => .suspended c d'' (u + 1)
          | .trapped t u => .trapped t (u + 1)

/-- On a well-formed counted stack the candidate quantum returns
    exactly what `execPartial` returns on the underlying list: the
    same constructor, remaining code, value list, trap and count of
    instructions used. -/
theorem execPartialD_toPartial {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (d : DStack), d.WF →
    (execPartialD maxStack env fuel code d).toPartial
      = execPartial maxStack env fuel code d.vals := by
  intro fuel
  induction fuel with
  | zero =>
      intro code d _
      cases code with
      | nil => rfl
      | cons _ _ => rfl
  | succ fuel ih =>
      intro code d hwf
      cases code with
      | nil => rfl
      | cons i code =>
          have hagree :=
            (stepD_agree (maxStack := maxStack) (env := env) (i := i) (d := d) hwf).1
          simp only [execPartialD, execPartial]
          cases hstep : stepD maxStack env i d with
          | error t =>
              rw [hstep] at hagree
              simp only [Except.map] at hagree
              rw [← hagree]
              rfl
          | ok d' =>
              have hwf' :=
                (stepD_agree (maxStack := maxStack) (env := env) (i := i) (d := d) hwf).2
                  d' hstep
              rw [hstep] at hagree
              simp only [Except.map] at hagree
              rw [← hagree]
              simp only
              have hrec := ih code d' hwf'
              cases hr : execPartialD maxStack env fuel code d' with
              | done d'' u =>
                  rw [hr] at hrec
                  simp only [PartialD.toPartial] at hrec ⊢
                  rw [← hrec]
              | suspended c d'' u =>
                  rw [hr] at hrec
                  simp only [PartialD.toPartial] at hrec ⊢
                  rw [← hrec]
              | trapped t u =>
                  rw [hr] at hrec
                  simp only [PartialD.toPartial] at hrec ⊢
                  rw [← hrec]

/-- The counted stack handed back on suspension is well-formed. -/
theorem execPartialD_suspended_wf {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (d : DStack)
      (c : List Instr) (d' : DStack) (u : Nat),
    d.WF →
    execPartialD maxStack env fuel code d = .suspended c d' u →
    d'.WF := by
  intro fuel
  induction fuel with
  | zero =>
      intro code d c d' u hwf h
      cases code with
      | nil => simp [execPartialD] at h
      | cons _ _ =>
          simp only [execPartialD] at h
          cases h; exact hwf
  | succ fuel ih =>
      intro code d c d' u hwf h
      cases code with
      | nil => simp [execPartialD] at h
      | cons i code =>
          simp only [execPartialD] at h
          cases hstep : stepD maxStack env i d with
          | error _ => simp [hstep] at h
          | ok d'' =>
              have hwf'' :=
                (stepD_agree (maxStack := maxStack) (env := env) (i := i) (d := d) hwf).2
                  d'' hstep
              simp only [hstep] at h
              cases hr : execPartialD maxStack env fuel code d'' with
              | done _ _ => simp [hr] at h
              | trapped _ _ => simp [hr] at h
              | suspended c' d''' u' =>
                  simp only [hr, PartialD.suspended.injEq] at h
                  obtain ⟨_, rfl, _⟩ := h
                  exact ih code d'' c' d''' u' hwf'' hr

/-- The counted stack handed back on completion is well-formed. -/
theorem execPartialD_done_wf {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (d d' : DStack) (u : Nat),
    d.WF →
    execPartialD maxStack env fuel code d = .done d' u →
    d'.WF := by
  intro fuel
  induction fuel with
  | zero =>
      intro code d d' u hwf h
      cases code with
      | nil =>
          simp only [execPartialD, PartialD.done.injEq] at h
          obtain ⟨rfl, _⟩ := h; exact hwf
      | cons _ _ => simp [execPartialD] at h
  | succ fuel ih =>
      intro code d d' u hwf h
      cases code with
      | nil =>
          simp only [execPartialD, PartialD.done.injEq] at h
          obtain ⟨rfl, _⟩ := h; exact hwf
      | cons i code =>
          simp only [execPartialD] at h
          cases hstep : stepD maxStack env i d with
          | error _ => simp [hstep] at h
          | ok d'' =>
              have hwf'' :=
                (stepD_agree (maxStack := maxStack) (env := env) (i := i) (d := d) hwf).2
                  d'' hstep
              simp only [hstep] at h
              cases hr : execPartialD maxStack env fuel code d'' with
              | suspended _ _ _ => simp [hr] at h
              | trapped _ _ => simp [hr] at h
              | done d''' u' =>
                  simp only [hr, PartialD.done.injEq] at h
                  obtain ⟨rfl, _⟩ := h
                  exact ih code d'' d''' u' hwf'' hr

/-- Entering from outside (external restore) goes through `ofList`,
    which rebuilds the depth from the real length once. -/
theorem execPartialD_ofList (maxStack : Nat) (env : List Value)
    (fuel : Nat) (code : List Instr) (s : List Value) :
    (execPartialD maxStack env fuel code (DStack.ofList s)).toPartial
      = execPartial maxStack env fuel code s :=
  execPartialD_toPartial fuel code (DStack.ofList s) (DStack.ofList_wf s)

/-- Resume after a suspension from the kept counted stack, with no
    `ofList` in between: the second quantum agrees with the list path
    resumed from the suspended list. -/
theorem execPartialD_resume {maxStack : Nat} {env : List Value}
    {fuel fuel' : Nat} {code c : List Instr} {d d' : DStack} {u : Nat}
    (hwf : d.WF)
    (h : execPartialD maxStack env fuel code d = .suspended c d' u) :
    execPartial maxStack env fuel code d.vals = .suspended c d'.vals u
    ∧ (execPartialD maxStack env fuel' c d').toPartial
        = execPartial maxStack env fuel' c d'.vals := by
  refine ⟨?_, ?_⟩
  · rw [← execPartialD_toPartial fuel code d hwf, h]; rfl
  · exact execPartialD_toPartial fuel' c d'
      (execPartialD_suspended_wf fuel code d c d' u hwf h)

end AxiomVM
