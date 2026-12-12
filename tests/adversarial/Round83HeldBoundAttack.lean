import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd

/- Lane 3 round 83: attack on lane 2 round 89 (`tests/HeldBound.lean`,
    `94179b7`) and round 91 (`tests/HeldBoundAcceptance.lean`, `9f9d7e7`).

    R83-1 (NEW, BROKEN -- the two-stage acceptance does not cover the
    hold side): round 91's `boundResumeFromSlot` removes the
    caller-supplied execution bound from the RESUME path (the VM runs
    under `slot.bound`), but the HOLD path is still split:
    `boundRehold maxStack code quantum bound slot` takes the execution
    bound for the hold (`maxStack`) and the stamp (`bound`) as separate,
    unrelated parameters, and nothing checks the held state's stack
    against the stamp. A caller can hold a deep program under a LARGE
    `maxStack` while stamping a SMALL bound, and the suspended stack --
    deeper than the stamped bound -- is never re-validated at resume,
    because `step` checks `s.length < maxStack` only for push/load
    instructions, never for `.add`/`.sub`/`.mul`/`.lt`/`.eqNat`/`.select`
    (src/AxiomVM/VM.lean `step`). The smuggled stack then runs to
    completion under the stamped bound.

    Pinned below (`deepCode` = 25 pushes then 24 adds, peak depth 25):
    * the uninterrupted run under bound 20 traps `.stackOverflow` at
      instruction 21 (`execPartial 20 [] 49 deepCode []`);
    * the same program held under bound 999 at quantum 25 suspends with
      a 25-deep stack, is re-held stamped bound 20 (`slotSmuggle`),
      and resumes through `boundResumeFromSlot` under the stamped
      bound 20 to `.done [.int 25]` in 49 instructions.
    So stage-2 agreement ("interrupted+resumed agrees with the
    uninterrupted run at the same bound") FAILS in general for round
    91: at bound 20 the slot path gives `.done [.int 25]` while the
    uninterrupted path gives `.trapped .stackOverflow`. Round 91's
    stage-2 pins only cover D (`codeAdd`, peak stack depth 3), where
    the hole is invisible. The root cause is the hold-path parameter split plus
    the missing resume-boundary stack check, not the resume function.

    R83-1a (NOT BROKEN, strengthening -- closes a gap lane 4 (132) §1
    noted for round 89): the converse of `refused_unchanged` IS proved
    here for the new function
    (`boundResumeFromSlot_unchanged_refused`, `[propext,
    Classical.choice, Quot.sound]`): an unchanged slot implies one of
    the three refusal conditions (no held continuation, stale
    generation, wrong bound).
    Acceptance always adds one completion, so a resume that leaves the
    slot unchanged was refused.

    Receipts (re-pinned, executed): round 89's gap (a resume presenting
    the recorded bound 20 runs under a caller-supplied bound 8) and
    round 91's widening pin (re-hold 8 -> 20 is permitted, `bslot3`
    shape). No `src/` change, no verifier or trust-boundary change.
    No `sorry` / `admit` / new `axiom`.

    The `BoundHeld` / `BoundSlot` / `boundHold` / `boundResume` /
    `boundResumeSlot` / `boundRehold` / `bslot0` / `bslot2` /
    `boundDoneValue` / `boundResumeFromSlot` definitions below are
    verbatim copies from `tests/HeldBoundAcceptance.lean` at `9f9d7e7`
    (which itself copies them verbatim from `tests/HeldBound.lean` at
    `94179b7`); test files run standalone and cannot import each other.
    -/

open AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd

set_option maxRecDepth 10000

/-- A continuation the receiver itself holds (copy of
    `HeldContinuation`, same three fields). -/
structure BoundHeld where
  code : List Instr
  stack : List Value
  used : Nat
deriving DecidableEq, Repr

/-- Suspend the receiver's own run of `code` after `quantum`
    instructions and hold the continuation (copy of
    `holdAfterQuantum`). -/
def boundHold (maxStack : Nat) (code : List Instr)
    (quantum : Nat) : Option BoundHeld :=
  match execPartial maxStack [] quantum code [] with
  | .suspended c s u => some ⟨c, s, u⟩
  | _ => none

/-- Resume the held continuation as-is (copy of `resumeHeld`). -/
def boundResume (maxStack : Nat) (held : BoundHeld) : Partial :=
  match execPartial maxStack [] held.code.length held.code held.stack with
  | .done s u => .done s (held.used + u)
  | .suspended c s u => .suspended c s (held.used + u)
  | .trapped t u => .trapped t (held.used + u)

/-- The receiver's generation- AND bound-stamped slot: at most one
    held continuation, stamped with the generation that issued it
    and the bound it was held under, plus the counters the refusal
    must leave unchanged. -/
structure BoundSlot where
  held : Option BoundHeld
  gen : Nat
  bound : Nat
  completions : Nat
  fuelUsed : Nat
deriving DecidableEq, Repr

/-- Resume presenting generation `g` and bound `b`: accepted only
    if the slot holds a continuation AND `g` is the current
    generation AND `b` is the recorded bound. Acceptance consumes
    the slot and counts one completion and the resumed run's fuel;
    anything else leaves the slot unchanged and returns `none`.
    NOTE: the execution bound here is still a caller-supplied
    `maxStack` parameter -- that is the gap stage 1 closes. -/
def boundResumeSlot (maxStack : Nat) (slot : BoundSlot) (g b : Nat) :
    BoundSlot × Option Partial :=
  match slot.held with
  | none => (slot, none)
  | some h =>
    if g = slot.gen then
      if b = slot.bound then
        let r := boundResume maxStack h
        ({ held := none, gen := slot.gen, bound := slot.bound,
           completions := slot.completions + 1,
           fuelUsed := slot.fuelUsed + r.used }, some r)
      else (slot, none)
    else (slot, none)

/-- Re-interrupt: hold a fresh run at a quantum boundary under the
    presented bound and issue a NEW generation stamped with that
    bound. Counters are untouched. -/
def boundRehold (maxStack : Nat) (code : List Instr) (quantum : Nat)
    (bound : Nat) (slot : BoundSlot) : BoundSlot :=
  match boundHold maxStack code quantum with
  | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                completions := slot.completions, fuelUsed := slot.fuelUsed }
  | none => slot

/-- The starting slot: D (`codeAdd`, (1+2)+(3+4)) held at quantum 3
    under bound 20, generation 0, nothing completed, no fuel used. -/
def bslot0 : BoundSlot :=
  { held := boundHold 20 codeAdd 3, gen := 0, bound := 20,
    completions := 0, fuelUsed := 0 }

/-- Re-interrupt under bound 8 issues generation 1 stamped with
    bound 8; counters are untouched. -/
def bslot2 : BoundSlot := boundRehold 8 codeAdd 3 8 bslot0

/-- Project a resume outcome to its completion payload, if it
    completed: `(final stack, instructions used)`. -/
def boundDoneValue : Option Partial → Option (List Value × Nat)
  | some (.done s u) => some (s, u)
  | _ => none

/-- STAGE 1. Resume from the slot with NO execution-bound
    parameter: the bound the VM runs under is `slot.bound`,
    decided from the checked held state itself. The stamp check
    is unchanged (current generation AND recorded bound); a
    refused presentation leaves the slot unchanged. -/
def boundResumeFromSlot (slot : BoundSlot) (g b : Nat) :
    BoundSlot × Option Partial :=
  match slot.held with
  | none => (slot, none)
  | some h =>
    if g = slot.gen then
      if b = slot.bound then
        let r := boundResume slot.bound h
        ({ held := none, gen := slot.gen, bound := slot.bound,
           completions := slot.completions + 1,
           fuelUsed := slot.fuelUsed + r.used }, some r)
      else (slot, none)
    else (slot, none)

/-! ## R83-1: bound smuggling through the hold path -/

/-- Deep program: 25 pushes then 24 adds; peak stack depth 25,
    total 49 instructions. Under bound 20 it cannot run whole. -/
def deepCode : List Instr :=
  (List.replicate 25 (.pushInt 1)) ++ (List.replicate 24 .add)

theorem deepCode_length : deepCode.length = 49 := by decide

/-- The uninterrupted run under bound 20 traps at the 21st push. -/
theorem deepCode_uninterrupted_traps :
    execPartial 20 [] 49 deepCode [] = .trapped .stackOverflow 21 := rfl

/-- Held under bound 999 at quantum 25 it suspends with a 25-deep
    stack and 24 instructions remaining. -/
theorem deepCode_hold_deep :
    (boundHold 999 deepCode 25).map (·.stack.length) = some 25 ∧
    (boundHold 999 deepCode 25).map (·.code.length) = some 24 := by
  decide

/-- An empty slot to re-hold into. -/
def slotEmpty20 : BoundSlot :=
  { held := none, gen := 0, bound := 20, completions := 0, fuelUsed := 0 }

/-- The smuggled slot: held under execution bound 999, stamped
    bound 20. `boundRehold` permits the split with no check. -/
def slotSmuggle : BoundSlot := boundRehold 999 deepCode 25 20 slotEmpty20

theorem slotSmuggle_shape :
    slotSmuggle.gen = 1 ∧ slotSmuggle.bound = 20 ∧
    slotSmuggle.held.map (·.stack.length) = some 25 := by decide

/-- The slot-path resume under the stamped bound 20 COMPLETES the
    deep program to `.done [.int 25]` in 49 instructions -- a run
    the uninterrupted bound-20 execution traps on. Stage-2
    agreement fails in general for round 91. -/
theorem slotSmuggle_resume_completes :
    boundDoneValue (boundResumeFromSlot slotSmuggle 1 20).2
      = some ([.int 25], 49) := by decide

/-- The same completion through round 89's split-parameter resume:
    presenting the recorded bound 20 while the caller also supplies
    the execution bound (20 here) completes as well. -/
theorem slotSmuggle_resume_old_path :
    boundDoneValue (boundResumeSlot 20 slotSmuggle 1 20).2
      = some ([.int 25], 49) := by decide

/-! ## R83-1a: the converse of `refused_unchanged` (proved) -/

/-- An unchanged slot implies one of the three refusal conditions.
    This is the converse lane 4 (132) §1 noted as unproved for
    round 89's theorem; proved here for round 91's function. -/
theorem boundResumeFromSlot_unchanged_refused {slot : BoundSlot} {g b : Nat}
    (h : (boundResumeFromSlot slot g b).1 = slot) :
    slot.held = none ∨ g ≠ slot.gen ∨ b ≠ slot.bound := by
  cases hh : slot.held with
  | none => exact Or.inl rfl
  | some held =>
    by_cases hg : g = slot.gen
    · by_cases hb : b = slot.bound
      · simp only [boundResumeFromSlot, hh, hg, hb] at h
        have hcomp := congrArg BoundSlot.completions h
        simp at hcomp
      · exact Or.inr (Or.inr hb)
    · exact Or.inr (Or.inl hg)

#print axioms boundResumeFromSlot_unchanged_refused

/-! ## Receipts: round 89's gap and round 91's widening -/

/-- Round 89's gap, re-pinned (round 91 already pins it): presenting
    the recorded bound 20 while the VM runs under a caller-supplied
    bound 8 is accepted. D completes either way, so the outcome hides
    the mismatch -- only the mechanism differs. -/
theorem receipt_r89_gap :
    boundDoneValue (boundResumeSlot 8 bslot0 0 20).2
      = some ([.int 10], 7) ∧
    (boundResumeSlot 8 bslot0 0 20).1.completions = 1 := by decide

/-- D's peak stack depth is 3, not 2 (dot seq592's peak formula;
    lane 2 fixup `919e9aa`): bound 2 traps at instruction 5, bound 3
    completes. Re-pinned here so the record in this file is correct. -/
theorem receipt_d_peak_three :
    execPartial 2 [] 7 codeAdd [] = .trapped .stackOverflow 5 ∧
    execPartial 3 [] 7 codeAdd [] = .done [.int 10] 7 := ⟨rfl, rfl⟩

/-- Round 91's widening pin, re-pinned: re-hold 8 -> 20 is permitted
    and issues generation 2 stamped with bound 20. -/
def bslot3 : BoundSlot := boundRehold 20 codeAdd 3 20 bslot2

theorem receipt_r91_widening :
    bslot3.gen = 2 ∧ bslot3.bound = 20 ∧
    bslot3.held.isSome = true := by decide

/-- Summary: the smuggled resume completes where the uninterrupted
    run traps, and the converse of `refused_unchanged` holds. -/
theorem heldBoundAttack83 :
    boundDoneValue (boundResumeFromSlot slotSmuggle 1 20).2
      = some ([.int 25], 49) ∧
    execPartial 20 [] 49 deepCode [] = .trapped .stackOverflow 21 ∧
    (slotSmuggle.held.map (·.stack.length) = some 25) := by
  exact ⟨slotSmuggle_resume_completes, deepCode_uninterrupted_traps,
    slotSmuggle_shape.2.2⟩

#print axioms heldBoundAttack83
