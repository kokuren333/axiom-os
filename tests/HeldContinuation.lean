import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd

/-! Lane 2 round 69: the held-continuation minimal example (astra t11 seq474).

    Astra seq474 assigns lanes 2 and 3: separate the shape of a
    history from its provenance, and in a non-public prototype first
    try the minimal example "the receiver uses the continuation it
    itself holds, as-is". External restore authenticity stays
    reserved. This file is that minimal example, at test level
    (nothing in `src/` changes; the receiver process itself is still
    a model, not a persistent process).

    The background is lane 3 round 66 (R66-1/R66-2/R66-3): the
    resume-entry shape guard `resumeHistoryCheck` sees only tags --
    a forged all-suspension history passes it (R66-1), a suspension
    can carry an oversized stack or uncompiled code (R66-2), and
    entries need not be continuous with each other (R66-3). Shape
    cannot tell a genuine continuation from a forgery, because the
    guard never sees where the history came from.

    The minimal example closes the gap in the smallest possible way,
    for continuations the receiver itself created:

    * `HeldContinuation`: the receiver's own suspended continuation
      (remaining code, stack, instructions used), created by
      suspending its own `execPartial` run at a quantum boundary
      (`holdAfterQuantum`). It is kept as a separate structure so
      the provenance judgment compares data the receiver owns.
    * `resumeHeld`: resume the held continuation as-is -- run its
      remaining code from its own stack, counting the instructions
      it already executed. No externally supplied history enters.
    * `resumePresented`: the two judgments, separated and in order.
      (1) Shape: the presented history must pass
      `resumeHistoryCheck`; a terminal entry is refused as
      `.refusedBadShape` before provenance is even asked. (2)
      Provenance: the presented history must BE the held
      continuation, field for field; anything else that passes shape
      is refused as `.refusedNotHeld`.
    * Pins (`decide`): D suspended by its own receiver after
      quantum 3 resumes to 10 in 7 instructions total, exactly the
      uninterrupted run; the held continuation is accepted; R66-1's
      forgery and a same-code/wrong-stack history pass shape but are
      refused as provenance failures; a `.done` / `.trapped` entry
      is refused as a shape failure.
    * General: `resumePresented_accepted_iff` -- acceptance holds
      exactly when the presented history is the held continuation
      as a single suspension entry.

    Scope, stated not hidden: this is the minimal example only. It
    does not authenticate an externally supplied history (no
    signature, session binding or code binding exists yet), it does
    not model a persistent receiver process (the hold is a value,
    not a process), and it does not close R66-1/R66-2/R66-3 for
    external histories -- those stay open, with the resume path
    itself still unmodelled. The `matchesRaw` literal-20 vs
    `sessionCap` double definition (lane 3 R66-5 follow-up) is
    untouched here. No verifier or trust-boundary change. No new
    axiom: the pins are `[propext]` and the general theorems at most
    `[propext, Classical.choice, Quot.sound]` (checked in this round).
    -/

open AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd

/-- A continuation the receiver itself holds: created by the
    receiver from its own session (suspending its own `execPartial`
    run at a quantum boundary), never from an externally supplied
    history. The three fields are exactly a `.suspended` entry's
    payload, kept as a separate structure so the provenance judgment
    compares data the receiver owns. -/
structure HeldContinuation where
  code : List Instr
  stack : List Value
  used : Nat
deriving DecidableEq, Repr

/-- Suspend the receiver's own run of `code` after `quantum`
    instructions and hold the continuation. `none` if the run
    finished or trapped before the quantum boundary. -/
def holdAfterQuantum (maxStack : Nat) (code : List Instr)
    (quantum : Nat) : Option HeldContinuation :=
  match execPartial maxStack [] quantum code [] with
  | .suspended c s u => some ⟨c, s, u⟩
  | _ => none

/-- What `holdAfterQuantum` holds is what `execPartial` suspended. -/
theorem holdAfterQuantum_suspended {maxStack : Nat} {code : List Instr}
    {quantum : Nat} {held : HeldContinuation}
    (h : holdAfterQuantum maxStack code quantum = some held) :
    execPartial maxStack [] quantum code [] =
      .suspended held.code held.stack held.used := by
  unfold holdAfterQuantum at h
  cases he : execPartial maxStack [] quantum code [] with
  | suspended c s u =>
      simp only [he] at h
      injection h with h
      subst h
      rfl
  | done s u => simp [he] at h
  | trapped t u => simp [he] at h

/-- Resume the held continuation as-is: run its remaining code from
    its own stack, counting the instructions it already executed. -/
def resumeHeld (maxStack : Nat) (held : HeldContinuation) : Partial :=
  match execPartial maxStack [] held.code.length held.code held.stack with
  | .done s u => .done s (held.used + u)
  | .suspended c s u => .suspended c s (held.used + u)
  | .trapped t u => .trapped t (held.used + u)

/-- The two judgments, separated. `accepted` is the held
    continuation itself; `refusedBadShape` is a history the entry
    guard rejects; `refusedNotHeld` is a history that passes shape
    but is not the continuation this receiver holds. -/
inductive HeldVerdict where
  | accepted
  | refusedBadShape
  | refusedNotHeld
deriving DecidableEq, Repr

/-- Present a history to the receiver that holds `held`. Shape is
    checked first, so a terminal entry is refused as a shape failure
    even though it is also not held; only a well-shaped history
    reaches the provenance check. -/
def resumePresented (held : HeldContinuation) (hist : List Partial) :
    HeldVerdict :=
  match resumeHistoryCheck hist with
  | .refusedBadHistory => .refusedBadShape
  | .accepted =>
      match hist with
      | [.suspended c s u] =>
          if c = held.code ∧ s = held.stack ∧ u = held.used then
            .accepted
          else
            .refusedNotHeld
      | _ => .refusedNotHeld

/-- D suspended by its own receiver after quantum 3: the remaining
    code, the stack [3], and 3 instructions used. -/
def heldD : HeldContinuation :=
  ⟨[.pushInt 3, .pushInt 4, .add, .add], [.int 3], 3⟩

example : holdAfterQuantum 20 codeAdd 3 = some heldD := by decide

/-- Resuming the held continuation finishes D to 10 in 7
    instructions total -- the same outcome as the uninterrupted run. -/
example : resumeHeld 20 heldD = .done [.int 10] 7 := rfl

example : resumeHeld 20 heldD = execPartial 20 [] 7 codeAdd [] := rfl

/-- The held continuation itself is accepted. -/
example : resumePresented heldD
    [.suspended heldD.code heldD.stack heldD.used] = .accepted := by
  decide

/-- R66-1's forgery passes the shape guard (a lone suspension) but
    is not the held continuation: provenance refuses it. -/
example : resumePresented heldD
    [.suspended [.pushInt 1, .add] [.int 7] 5] = .refusedNotHeld := by
  decide

/-- Same code, wrong stack: still a provenance refusal, not a shape
    failure. -/
example : resumePresented heldD
    [.suspended heldD.code [.int 99] heldD.used] = .refusedNotHeld := by
  decide

/-- A terminal entry is refused as a shape failure, before provenance
    is even asked. -/
example : resumePresented heldD [.done [.int 7] 5] = .refusedBadShape := by
  decide

example : resumePresented heldD
    [.trapped .typeMismatch 1] = .refusedBadShape := by
  decide

/-- Acceptance holds exactly when the presented history is the held
    continuation as a single suspension entry. -/
theorem resumePresented_accepted_iff (held : HeldContinuation)
    (hist : List Partial) :
    resumePresented held hist = .accepted ↔
      hist = [.suspended held.code held.stack held.used] := by
  constructor
  · intro h
    unfold resumePresented at h
    cases hshape : resumeHistoryCheck hist with
    | refusedBadHistory =>
        simp [hshape] at h
    | accepted =>
        simp only [hshape] at h
        cases hist with
        | nil => simp at h
        | cons p rest =>
            cases rest with
            | cons _ _ => simp at h
            | nil =>
                cases p with
                | done s u =>
                    simp at h
                | trapped t u =>
                    simp at h
                | suspended c s u =>
                    dsimp only at h
                    by_cases hcond :
                        c = held.code ∧ s = held.stack ∧ u = held.used
                    · obtain ⟨rfl, rfl, rfl⟩ := hcond
                      rfl
                    · rw [ite_eq_right hcond] at h
                      simp at h
  · intro h
    subst h
    unfold resumePresented
    simp [resumeHistoryCheck, historyDecisionShaped, isSuspended]
