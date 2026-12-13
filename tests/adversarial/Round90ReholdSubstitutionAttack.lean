import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd
import AxiomProofs.CompileDepthTail

/-! Lane 3 round 90: the lane-2 round-100 model does not authenticate
    the code being re-held (scope note on `tests/HeldBoundResumeCheck.lean`).

    Round 100's `boundReholdSingle` closes the hold/stamp split: one
    bound runs the hold and stamps the slot. What it does NOT do is
    tie the re-held code to the code previously held: `boundReholdSingle
    bound code quantum slot` takes `code` as a free caller parameter
    and re-runs it from scratch, discarding whatever the slot held.
    A re-hold can therefore substitute an entirely different program
    into the slot -- same bound, generation bumped by one -- and the
    checked resume will accept it provided only that the substitute
    fits the stamp. This is the same provenance-blind family as R66-1
    (forged history accepted) and R69-1 (held continuation replayable),
    now at the model level.

    Pinned below (all `decide` / `rfl`, axioms `[propext]` or none
    beyond the pins):
    * `bslotSingle` (lane 2's own definition: D re-held under one
      bound 20, generation 1) holds the D remainder (4 instructions).
    * Re-holding the two-instruction program `[.pushInt 7, .pushInt 8]`
      at quantum 1 into that slot issues generation 2 stamped 20 and
      replaces the held code: the slot now holds 1 remaining
      instruction, stack `[.int 7]` -- the D remainder is gone.
    * The checked resume accepts the substituted slot (1 + peakDepth
      `[.pushInt 8]` = 2 <= 20) and completes to `[.int 8, .int 7]` --
      a value the original D program could never produce.
    * The stack-fit check itself still holds: the substituted
      program fits the stamp, so this is NOT a bypass of
      `boundResumeChecked` -- the check never claimed code identity,
      only stack fit. The residual point is that the model's safety
      rests entirely on that check plus the generation/bound stamp
      match; code identity is unauthenticated.

    Scope: comparison-model only, same as round 100. No `src/` change,
    no verifier or trust-boundary change. R83-1 / unverified item 99
    stays OPEN; this note is appended to item 99 rather than a new
    item. No `sorry` / `admit`.
-/

open AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd
open AxiomProofs.CompileDepthTail

set_option maxRecDepth 10000

/-- A continuation the receiver itself holds (verbatim copy from
    `tests/HeldBoundResumeCheck.lean`). -/
structure BoundHeld where
  code : List Instr
  stack : List Value
  used : Nat
deriving DecidableEq, Repr

/-- Suspend the receiver's own run of `code` after `quantum`
    instructions and hold the continuation (verbatim copy). -/
def boundHold (maxStack : Nat) (code : List Instr)
    (quantum : Nat) : Option BoundHeld :=
  match execPartial maxStack [] quantum code [] with
  | .suspended c s u => some ⟨c, s, u⟩
  | _ => none

/-- Resume the held continuation as-is (verbatim copy). -/
def boundResume (maxStack : Nat) (held : BoundHeld) : Partial :=
  match execPartial maxStack [] held.code.length held.code held.stack with
  | .done s u => .done s (held.used + u)
  | .suspended c s u => .suspended c s (held.used + u)
  | .trapped t u => .trapped t (held.used + u)

/-- The receiver's generation- AND bound-stamped slot (verbatim copy). -/
structure BoundSlot where
  held : Option BoundHeld
  gen : Nat
  bound : Nat
  completions : Nat
  fuelUsed : Nat
deriving DecidableEq, Repr

/-- Resume with the stack re-validated against the stamp (verbatim
    copy of round 100's `boundResumeChecked`). -/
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

/-- Project a resume outcome to its completion payload, if it
    completed (verbatim copy). -/
def boundDoneValue : Option Partial → Option (List Value × Nat)
  | some (.done s u) => some (s, u)
  | _ => none

/-- Re-hold with ONE bound used both to run the hold and to stamp
    the slot (verbatim copy of round 100's `boundReholdSingle`). -/
def boundReholdSingle (bound : Nat) (code : List Instr) (quantum : Nat)
    (slot : BoundSlot) : BoundSlot :=
  match boundHold bound code quantum with
  | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                completions := slot.completions, fuelUsed := slot.fuelUsed }
  | none => slot

/-- An empty slot to re-hold into (verbatim copy). -/
def slotEmpty20 : BoundSlot :=
  { held := none, gen := 0, bound := 20, completions := 0, fuelUsed := 0 }

/-- D re-held under one bound 20: generation 1, stamped 20, holding
    the quantum-3 continuation (verbatim copy of round 100's
    `bslotSingle`). -/
def bslotSingle : BoundSlot := boundReholdSingle 20 codeAdd 3 slotEmpty20

/-- The substitute program: two pushes, held at quantum 1. -/
def substCode : List Instr := [.pushInt 7, .pushInt 8]

/-- Re-holding the substitute into the D slot: generation 2, still
    stamped 20, holding the substitute remainder. -/
def bslotSubst : BoundSlot := boundReholdSingle 20 substCode 1 bslotSingle

/-- Baseline: the D slot holds the 4-instruction remainder. -/
example : bslotSingle.gen = 1 := by decide
example : bslotSingle.bound = 20 := by decide
example : bslotSingle.held.map (·.code.length) = some 4 := by decide
example : bslotSingle.held.map (·.stack) = some [.int 3] := by decide

/-- The re-hold substitutes the code: 1 remaining instruction,
    stack `[.int 7]`; the D remainder is gone. -/
example : bslotSubst.gen = 2 := by decide
example : bslotSubst.bound = 20 := by decide
example : bslotSubst.held.map (·.code.length) = some 1 := by decide
example : bslotSubst.held.map (·.code) = some [.pushInt 8] := by decide
example : bslotSubst.held.map (·.stack) = some [.int 7] := by decide

/-- The checked resume accepts the substituted slot: the substitute
    fits the stamp (1 + 1 = 2 <= 20). -/
example : (bslotSubst.held.map (fun h =>
    (h.stack.length : Int) + peakDepth h.code)).getD 99 = 2 := by decide

/-- ...and completes to a value D could never produce. -/
example : boundDoneValue (boundResumeChecked bslotSubst 2 20).2
    = some ([.int 8, .int 7], 2) := by decide
example : (boundResumeChecked bslotSubst 2 20).1.completions = 1 := by decide

/-- Contrast: the same slot still refuses a stale generation, so the
    substitution goes through the stamp match, not around it. -/
example : (boundResumeChecked bslotSubst 1 20).1 = bslotSubst := by decide
example : (boundResumeChecked bslotSubst 1 20).2.isNone = true := by decide

/-- Summary: re-hold substitutes code (generation 2, bound still 20,
    D remainder replaced by the substitute remainder) and the checked
    resume completes the substitute to `[.int 8, .int 7]`. -/
theorem reholdSubstitutesCode90 :
    bslotSubst.gen = 2 ∧ bslotSubst.bound = 20 ∧
    bslotSubst.held.map (·.code) = some [.pushInt 8] ∧
    boundDoneValue (boundResumeChecked bslotSubst 2 20).2
      = some ([.int 8, .int 7], 2) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

#print axioms reholdSubstitutesCode90
