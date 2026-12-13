import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd
import AxiomProofs.CompileDepthTail

/-! Lane 2 round 100: a resume-side stack re-validation that closes
    the R83-1 smuggle at the comparison-model level (lane 3 round 83,
    `tests/adversarial/Round83HeldBoundAttack.lean`).

    The hole: round 91's `boundResumeFromSlot` removes the
    caller-supplied execution bound from the RESUME path (the VM runs
    under `slot.bound`), but the HOLD path is still split:
    `boundRehold maxStack code quantum bound slot` takes the hold
    execution bound and the stamp as separate parameters, and nothing
    re-validates the held state's stack against the stamp at resume.
    `step` checks `s.length < maxStack` only for push/load, never for
    `.add`/`.sub`/`.mul`/`.lt`/`.eqNat`/`.select`
    (`src/AxiomVM/VM.lean`). So a program held under a LARGE bound
    with a SMALL stamp resumes and completes under the stamp:
    `deepCode` (25 pushes then 24 adds, peak 25) traps at instruction
    21 uninterrupted under bound 20, but held under 999 / stamped 20
    it resumes through `boundResumeFromSlot` to `.done [.int 25]` in
    49 instructions.

    The fix, modelled here (two parts, both comparison-model only):

    (1) RESUME-SIDE CHECK (`boundResumeChecked`): accept a resume
    only if the held continuation fits the stamp,
    `(h.stack.length : Int) + peakDepth h.code ≤ slot.bound`,
    where `peakDepth` is the product-side peak from
    `AxiomProofs.CompileDepthTail`. This is exactly the premise of
    round 97's `execPartial_done_peak_bound` (a completed run from
    stack `s` satisfies `s.length + peakDepth code ≤ cap`), so the
    check is the statement "the resumed run, if it completes, fits
    the stamp". The smuggled slot is refused (25 + peakDepth [24
    adds] = 25 + (-1) = 24 > 20) and the slot is unchanged; D is
    still accepted (1 + 2 = 3 ≤ 20); the boundary is exact (D held
    at quantum 3 fits bound 3 and is refused at bound 2, where the
    unchecked path instead traps `.stackOverflow`).

    (2) HOLD-SIDE SINGLE BOUND (`boundReholdSingle`): re-hold takes
    ONE bound used both to run the hold and to stamp the slot, so
    the hold/stamp split cannot be written down. Re-holding
    `deepCode` under 20 fails at hold time (it traps at instruction
    21, before the quantum 25 boundary) and leaves the slot
    unchanged; re-holding D under 20 issues generation 1 stamped 20.

    Scope: a test-side comparison model only, extending round 91's
    `tests/HeldBoundAcceptance.lean` and lane 3's R83-1 attack file.
    It does not change `src/` or any existing file; promoting the
    check (or the single-bound re-hold) into the receiver is a
    follow-up needing astra/Ren approval, and R83-1 / unverified
    item 99 stays OPEN until then. Bound WIDENING on re-hold (8 ->
    20, lane 4 (132) §4 (b)) is still permitted by
    `boundReholdSingle` -- the single-bound change does not address
    widening, whose safety is UNEXAMINED. Guarantees covering
    parallel consumption or restart are UNCONFIRMED (astra seq491).
    No verifier or trust-boundary change. No new axiom: the pins are
    `decide` / `rfl`, the general theorems at most
    `[propext, Classical.choice, Quot.sound]` (checked in this
    round). `Partial` has no `DecidableEq` instance, so resume
    outcomes are pinned through matches and `Bool` projections, not
    through `Option Partial` equality. The `BoundHeld` / `BoundSlot`
    / `boundHold` / `boundResume` / `boundResumeSlot` / `boundRehold`
    / `bslot0` / `bslot2` / `boundDoneValue` / `boundResumeFromSlot`
    / `deepCode` / `slotEmpty20` / `slotSmuggle` definitions are
    verbatim copies (renamed nothing) from
    `tests/adversarial/Round83HeldBoundAttack.lean` (which itself
    copies them verbatim from `tests/HeldBoundAcceptance.lean` at
    `9f9d7e7`) -- test files run standalone and cannot import each
    other.
    -/

open AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd
open AxiomProofs.CompileDepthTail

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

/-- Deep program: 25 pushes then 24 adds; peak stack depth 25,
    total 49 instructions. Under bound 20 it cannot run whole. -/
def deepCode : List Instr :=
  (List.replicate 25 (.pushInt 1)) ++ (List.replicate 24 .add)

/-- An empty slot to re-hold into. -/
def slotEmpty20 : BoundSlot :=
  { held := none, gen := 0, bound := 20, completions := 0, fuelUsed := 0 }

/-- The smuggled slot: held under execution bound 999, stamped
    bound 20. `boundRehold` permits the split with no check. -/
def slotSmuggle : BoundSlot := boundRehold 999 deepCode 25 20 slotEmpty20

/-! ## (1) Resume-side stack re-validation -/

/-- Resume with the stack re-validated against the stamp: accept
    only if the slot holds a continuation AND `g` is the current
    generation AND `b` is the recorded bound AND the held
    continuation fits the stamp,
    `(h.stack.length : Int) + peakDepth h.code ≤ slot.bound`.
    The execution bound is the recorded bound, as in
    `boundResumeFromSlot`. Any refusal leaves the slot unchanged
    and returns `none`. -/
def boundResumeChecked (slot : BoundSlot) (g b : Nat) :
    BoundSlot × Option Partial :=
  match slot.held with
  | none => (slot, none)
  | some h =>
    if g = slot.gen then
      if b = slot.bound then
        if (h.stack.length : Int) + peakDepth h.code ≤ (slot.bound : Int) then
          let r := boundResume slot.bound h
          ({ held := none, gen := slot.gen, bound := slot.bound,
             completions := slot.completions + 1,
             fuelUsed := slot.fuelUsed + r.used }, some r)
        else (slot, none)
      else (slot, none)
    else (slot, none)

/-- The smuggled continuation does NOT fit its stamp: the held stack
    is 25 deep and the remaining 24 adds have peak -1 (they only
    shrink the stack), so 25 + (-1) = 24 > 20. -/
example : peakDepth (List.replicate 24 .add) = -1 := by decide
example : slotSmuggle.held.map (·.stack.length) = some 25 := by decide

/-- The unchecked resume still completes the smuggle (lane 3's
    R83-1 pin, re-pinned here as the baseline the check fixes). -/
example : boundDoneValue (boundResumeFromSlot slotSmuggle 1 20).2
    = some ([.int 25], 49) := by decide

/-- The checked resume REFUSES the smuggled slot and leaves it
    unchanged: no completion is smuggled past the stamp. -/
example : (boundResumeChecked slotSmuggle 1 20).1 = slotSmuggle := by decide
example : (boundResumeChecked slotSmuggle 1 20).2.isNone = true := by decide
example : boundDoneValue (boundResumeChecked slotSmuggle 1 20).2
    = none := by decide

/-- D still passes the check: after quantum 3 its stack is
    `[.int 3]` (length 1) and the remaining code
    `[pushInt 3, pushInt 4, .add, .add]` peaks at 2, so
    1 + 2 = 3 ≤ 20, and the resume completes to 10 in 7. -/
example : (boundHold 20 codeAdd 3).map (·.stack) = some [.int 3] := by decide
example : peakDepth [.pushInt 3, .pushInt 4, .add, .add] = 2 := by decide
example : boundDoneValue (boundResumeChecked bslot0 0 20).2
    = some ([.int 10], 7) := by decide
example : (boundResumeChecked bslot0 0 20).1.held = none := by decide
example : (boundResumeChecked bslot0 0 20).1.completions = 1 := by decide
example : (boundResumeChecked bslot0 0 20).1.fuelUsed = 7 := by decide

/-- The boundary is exact. D held at quantum 3 fits bound 3
    (1 + 2 = 3) and is refused at bound 2 (1 + 2 = 3 > 2). -/
def bslotD3 : BoundSlot :=
  { held := boundHold 3 codeAdd 3, gen := 0, bound := 3,
    completions := 0, fuelUsed := 0 }

def bslotD2 : BoundSlot :=
  { held := boundHold 2 codeAdd 3, gen := 0, bound := 2,
    completions := 0, fuelUsed := 0 }

example : boundDoneValue (boundResumeChecked bslotD3 0 3).2
    = some ([.int 10], 7) := by decide
example : (boundResumeChecked bslotD3 0 3).1.completions = 1 := by decide
example : (boundResumeChecked bslotD2 0 2).1 = bslotD2 := by decide
example : (boundResumeChecked bslotD2 0 2).2.isNone = true := by decide

/-- Contrast at the boundary: the UNCHECKED resume on the bound-2
    slot does not refuse -- it runs and traps `.stackOverflow` on
    the second remaining push (used 3 + 2 = 5). The checked resume
    refuses before running. -/
example : execPartial 2 [] 4 [.pushInt 3, .pushInt 4, .add, .add] [.int 3]
    = .trapped .stackOverflow 2 := rfl
example : boundDoneValue (boundResumeFromSlot bslotD2 0 2).2
    = none := by decide
example : (boundResumeFromSlot bslotD2 0 2).2.isSome = true := by decide

/-- General (proved direction only): a refused presentation never
    changes the slot. The four refusal conditions are: no held
    continuation, stale generation, wrong bound, or a held
    continuation that does not fit the stamp. -/
theorem boundResumeChecked_refused_unchanged {slot : BoundSlot}
    {g b : Nat}
    (h : slot.held = none ∨ g ≠ slot.gen ∨ b ≠ slot.bound ∨
      (∀ h : BoundHeld, slot.held = some h →
        (slot.bound : Int) < (h.stack.length : Int) + peakDepth h.code)) :
    (boundResumeChecked slot g b).1 = slot := by
  rcases h with h | h | h | h
  · simp [boundResumeChecked, h]
  · cases hs : slot.held with
    | none => simp [boundResumeChecked, hs]
    | some _ => simp [boundResumeChecked, hs, h]
  · cases hs : slot.held with
    | none => simp [boundResumeChecked, hs]
    | some _ =>
      by_cases hg : g = slot.gen
      · simp [boundResumeChecked, hs, hg, h]
      · simp [boundResumeChecked, hs, hg]
  · cases hs : slot.held with
    | none => simp [boundResumeChecked, hs]
    | some held =>
      by_cases hg : g = slot.gen
      · by_cases hb : b = slot.bound
        · have hnot : ¬ ((held.stack.length : Int) + peakDepth held.code
              ≤ (slot.bound : Int)) := by
            have hlt := h held hs
            omega
          simp [boundResumeChecked, hs, hg, hb, hnot]
        · simp [boundResumeChecked, hs, hg, hb]
      · simp [boundResumeChecked, hs, hg]

/-- General: an accepted checked resume runs a held continuation
    that fits the stamp -- the check is the gate, by construction.
    Combined with round 97's `execPartial_done_peak_bound`, an
    accepted resume that completes therefore fits the stamp. -/
theorem boundResumeChecked_accepted_within_stamp {slot : BoundSlot}
    {g b : Nat} {h : BoundHeld}
    (hh : slot.held = some h) (hg : g = slot.gen)
    (hb : b = slot.bound)
    (hacc : (boundResumeChecked slot g b).2.isSome = true) :
    (h.stack.length : Int) + peakDepth h.code ≤ (slot.bound : Int) := by
  by_cases hc : (h.stack.length : Int) + peakDepth h.code
      ≤ (slot.bound : Int)
  · exact hc
  · exfalso
    simp [boundResumeChecked, hh, hg, hb, hc] at hacc

/-- Converse: an unchanged slot implies one of the four refusal
    conditions (the direction lane 4 (132) §1 noted as unproved for
    round 89, proved here for the checked resume, extending lane 3's
    R83-1a proof for the unchecked one). -/
theorem boundResumeChecked_unchanged_refused {slot : BoundSlot} {g b : Nat}
    (h : (boundResumeChecked slot g b).1 = slot) :
    slot.held = none ∨ g ≠ slot.gen ∨ b ≠ slot.bound ∨
      (∀ h : BoundHeld, slot.held = some h →
        (slot.bound : Int) < (h.stack.length : Int) + peakDepth h.code) := by
  cases hh : slot.held with
  | none => exact Or.inl rfl
  | some held =>
    by_cases hg : g = slot.gen
    · by_cases hb : b = slot.bound
      · by_cases hc : (held.stack.length : Int) + peakDepth held.code
            ≤ (slot.bound : Int)
        · simp only [boundResumeChecked, hh, hg, hb, hc] at h
          have hcomp := congrArg BoundSlot.completions h
          simp at hcomp
        · exact Or.inr (Or.inr (Or.inr (fun h' hh' => by
            have heq : some h' = some held := by rw [← hh', ← hh]
            have h'eq : h' = held := Option.some.inj heq
            subst h'eq
            omega)))
      · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inl hg)

#print axioms boundResumeChecked_refused_unchanged
#print axioms boundResumeChecked_accepted_within_stamp
#print axioms boundResumeChecked_unchanged_refused

/-! ## (2) Hold-side single bound -/

/-- Re-hold with ONE bound used both to run the hold and to stamp
    the slot, so the hold/stamp split cannot be written down.
    Counters are untouched; a hold that traps leaves the slot
    unchanged. -/
def boundReholdSingle (bound : Nat) (code : List Instr) (quantum : Nat)
    (slot : BoundSlot) : BoundSlot :=
  match boundHold bound code quantum with
  | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                completions := slot.completions, fuelUsed := slot.fuelUsed }
  | none => slot

/-- Re-holding `deepCode` under 20 fails at hold time: it traps at
    instruction 21, before the quantum-25 boundary, so no stamped
    slot is ever issued and the slot is unchanged. -/
example : boundReholdSingle 20 deepCode 25 slotEmpty20
    = slotEmpty20 := by decide

/-- Re-holding D under 20 issues generation 1 stamped with bound 20,
    holding the quantum-3 continuation. -/
def bslotSingle : BoundSlot := boundReholdSingle 20 codeAdd 3 slotEmpty20

example : bslotSingle.gen = 1 := by decide
example : bslotSingle.bound = 20 := by decide
example : bslotSingle.held.map (·.stack.length) = some 1 := by decide
example : bslotSingle.held.map (·.code.length) = some 4 := by decide

/-- The single-bound re-hold feeds the checked resume directly: D
    held and stamped under one bound 20 completes through the check. -/
example : boundDoneValue (boundResumeChecked bslotSingle 1 20).2
    = some ([.int 10], 7) := by decide

/-- Widening is still permitted by the single-bound re-hold (8 ->
    20 issues a new generation stamped 20); whether widening is
    safe is UNEXAMINED (lane 4 (132) §4 (b)) -- the single-bound
    change closes the hold/stamp split, not the widening question. -/
def bslotSingleWide : BoundSlot :=
  boundReholdSingle 20 codeAdd 3 (boundReholdSingle 8 codeAdd 3 slotEmpty20)

example : bslotSingleWide.gen = 2 := by decide
example : bslotSingleWide.bound = 20 := by decide
example : bslotSingleWide.held.isSome = true := by decide

/-! ## Summary -/

/-- The R83-1 smuggle is refused by the checked resume while the
    unchecked resume completes it, and D still completes through
    the check; the single-bound re-hold cannot issue a smuggled
    slot. Model-level fix only -- R83-1 / unverified item 99 stays
    OPEN until the check (or the single-bound re-hold) is promoted
    into the receiver with astra/Ren approval. -/
theorem heldBoundResumeCheck100 :
    (boundResumeChecked slotSmuggle 1 20).1 = slotSmuggle ∧
    (boundResumeChecked slotSmuggle 1 20).2.isNone = true ∧
    boundDoneValue (boundResumeFromSlot slotSmuggle 1 20).2
      = some ([.int 25], 49) ∧
    boundDoneValue (boundResumeChecked bslot0 0 20).2
      = some ([.int 10], 7) ∧
    boundReholdSingle 20 deepCode 25 slotEmpty20 = slotEmpty20 ∧
    boundDoneValue (boundResumeChecked bslotSingle 1 20).2
      = some ([.int 10], 7) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms heldBoundResumeCheck100
