import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd
import AxiomProofs.CompileDepthTail

/-! Lane 2 round 106: bound WIDENING on re-hold is unsafe at the
    comparison-model level (lane 4 (132) §4 (b), carried open through
    rounds 90-104 as "safety UNEXAMINED").

    The question: round 100's `boundReholdSingle` closes the
    hold/stamp split (one bound runs the hold and stamps the slot),
    and round 104's `idRehold` binds code identity at re-hold -- but
    both still permit re-holding under a WIDER bound (8 -> 20). Is
    widening safe? This file answers NO, by pinning the exact
    mechanism.

    The demonstration program is `codeR12` (12 pushes then 11 adds,
    peak stack depth 12, 23 instructions, value 12):

    (1) Under bound 8 it cannot complete: the uninterrupted run
    traps `.stackOverflow` (9th instruction). Held at quantum 3
    under stamp 8, the checked resume refuses it (held stack 3 +
    remaining peak 9 = 12 > 8) and leaves the slot unchanged --
    the receiver's stamp-8 admission decision, enforced.
    (2) A widening re-hold to 20 re-issues the SAME held work
    (identical held stack and code, pinned below -- widening
    changes only the stamp, not the work) stamped 20, and the
    checked resume then accepts it and completes to `[.int 12]`
    in 23 instructions. The program the receiver refused to
    complete under stamp 8 completes after re-stamping wider.
    The stamp is a policy decision (an admitted budget); re-hold
    lets the presenter re-issue it wider with no new admission
    check. This is a monotonicity violation in the CHERI sense
    (lane 4 (133) §3 mapping: permissions may only narrow).
    Note this is NOT the R83-1 hold/stamp split: the widened
    slot's continuation was genuinely produced under bound 20
    (`boundHold` re-runs from the start), so the split stays
    closed -- widening is a separate hole on top of the closed
    split.

    The fix direction, modelled here (comparison model only):
    `boundReholdNarrow` accepts a re-hold only when the new
    bound is `≤` the recorded bound. Widening is refused and the
    slot is left exactly unchanged (general theorem
    `boundReholdNarrow_refused_unchanged`); re-holding at the
    same bound is accepted (equality is not widening); narrowing
    preserves completion for programs fitting the narrower stamp
    (D re-held 20 -> 5 still completes to `[.int 10]` in 7).
    Narrowing alone does not close R83-1: it is built on top of
    `boundReholdSingle`, so the hold/stamp split stays closed by
    construction, and the checked resume still does the fit
    enforcement.

    Scope: a test-side comparison model only, extending round
    100's `tests/HeldBoundResumeCheck.lean` and round 104's
    `tests/CodeIdentityRehold.lean`. It does not change `src/`
    or any existing file; promoting the narrowing condition (or
    the checked resume, or the identity binding) into the
    receiver is a follow-up needing astra/Ren approval, and
    R83-1 / unverified item 99 stays OPEN until then. Parallel
    consumption / restart guarantees are UNCONFIRMED (astra
    seq491). No verifier or trust-boundary change. No new axiom:
    the pins are `decide` / `rfl`, the general theorems at most
    `[propext, Quot.sound]` (checked in this round). `Partial`
    has no `DecidableEq` instance, so trap outcomes are pinned
    through the `partialTrap` projection. The `BoundHeld` /
    `BoundSlot` / `boundHold` / `boundResume` / `boundDoneValue`
    / `boundResumeChecked` / `boundReholdSingle` definitions
    are verbatim copies (renamed nothing) from
    `tests/HeldBoundResumeCheck.lean` -- test files run
    standalone and cannot import each other.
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

/-- Project a resume outcome to its completion payload, if it
    completed: `(final stack, instructions used)`. -/
def boundDoneValue : Option Partial → Option (List Value × Nat)
  | some (.done s u) => some (s, u)
  | _ => none

/-- Project a `Partial` outcome to its trap kind, if it trapped
    (`Partial` has no `DecidableEq`, so outcomes are pinned
    through this projection, not through `Option Partial`
    equality). -/
def partialTrap : Partial → Option Trap
  | .trapped t _ => some t
  | _ => none

/-- Resume with the stack re-validated against the stamp: accept
    only if the slot holds a continuation AND `g` is the current
    generation AND `b` is the recorded bound AND the held
    continuation fits the stamp,
    `(h.stack.length : Int) + peakDepth h.code ≤ slot.bound`.
    Any refusal leaves the slot unchanged and returns `none`. -/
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

/-- Re-hold with ONE bound used both to run the hold and to stamp
    the slot, so the hold/stamp split cannot be written down. -/
def boundReholdSingle (bound : Nat) (code : List Instr) (quantum : Nat)
    (slot : BoundSlot) : BoundSlot :=
  match boundHold bound code quantum with
  | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                completions := slot.completions, fuelUsed := slot.fuelUsed }
  | none => slot

/-! ## The widening demonstration -/

/-- Right-nested 12 ones as instructions: 12 pushes then 11 adds.
    Peak stack depth 12, 23 instructions, value 12. -/
def codeR12 : List Instr :=
  (List.replicate 12 (.pushInt 1)) ++ (List.replicate 11 .add)

example : peakDepth codeR12 = 12 := by decide
example : codeR12.length = 23 := by decide

/-- Under bound 8 the program cannot complete: the 9th instruction
    (the 9th push, stack already 8 deep) traps `.stackOverflow`. -/
example : execPartial 8 [] 23 codeR12 []
    = .trapped .stackOverflow 9 := rfl
example : partialTrap (execPartial 8 [] 23 codeR12 [])
    = some .stackOverflow := by decide
example : boundDoneValue (some (execPartial 8 [] 23 codeR12 []))
    = none := by decide

/-- Under bound 20 the same program completes to 12 in 23. -/
example : boundDoneValue (some (execPartial 20 [] 23 codeR12 []))
    = some ([.int 12], 23) := by decide

/-- An empty slot stamped 8 to re-hold into. -/
def slotEmpty8 : BoundSlot :=
  { held := none, gen := 0, bound := 8, completions := 0, fuelUsed := 0 }

/-- Held at quantum 3 under bound 8: generation 1, stamp 8, held
    stack 3 deep, 20 instructions remaining. -/
def slotR8 : BoundSlot := boundReholdSingle 8 codeR12 3 slotEmpty8

example : slotR8.gen = 1 := by decide
example : slotR8.bound = 8 := by decide
example : slotR8.held.map (·.stack.length) = some 3 := by decide
example : slotR8.held.map (·.code.length) = some 20 := by decide
example : slotR8.held.map (fun h => peakDepth h.code) = some 9 := by decide

/-- The checked resume REFUSES the stamp-8 slot: 3 + 9 = 12 > 8.
    The stamp-8 admission decision is enforced -- and the slot
    is left unchanged. -/
example : (boundResumeChecked slotR8 1 8).1 = slotR8 := by decide
example : (boundResumeChecked slotR8 1 8).2.isNone = true := by decide
example : boundDoneValue (boundResumeChecked slotR8 1 8).2
    = none := by decide

/-- Contrast: the UNCHECKED resume on the same slot does not
    refuse -- it runs under bound 8 and traps `.stackOverflow`.
    The check refuses before running. -/
example : (slotR8.held.map fun h => partialTrap (boundResume 8 h))
    = some (some .stackOverflow) := by decide

/-- WIDENING: re-holding the same code under 20 issues
    generation 2 stamped 20. -/
def slotR20 : BoundSlot := boundReholdSingle 20 codeR12 3 slotR8

example : slotR20.gen = 2 := by decide
example : slotR20.bound = 20 := by decide

/-- Widening changes ONLY the stamp, not the held work: the held
    stack and code are identical to the stamp-8 slot's. -/
example : slotR20.held.map (·.stack) = slotR8.held.map (·.stack) := by decide
example : slotR20.held.map (·.code) = slotR8.held.map (·.code) := by decide
example : slotR20.held.map (·.used) = slotR8.held.map (·.used) := by decide

/-- ...and the checked resume now ACCEPTS it: 3 + 9 = 12 ≤ 20,
    completing to `[.int 12]` in 23 instructions. The program
    the receiver refused to complete under stamp 8 completes
    after re-stamping wider. This is the monotonicity violation:
    the stamp-8 admission decision is overturned by a re-hold
    with no new admission check. -/
example : boundDoneValue (boundResumeChecked slotR20 2 20).2
    = some ([.int 12], 23) := by decide
example : (boundResumeChecked slotR20 2 20).1.completions = 1 := by decide
example : (boundResumeChecked slotR20 2 20).1.fuelUsed = 23 := by decide

/-! ## The fix direction: monotone-narrowing re-hold (model only) -/

/-- Re-hold accepting only a bound `≤` the recorded bound:
    widening is refused with the slot left exactly unchanged;
    re-holding at the same bound, or narrower, goes through
    `boundReholdSingle` (so the hold/stamp split stays closed). -/
def boundReholdNarrow (bound : Nat) (code : List Instr) (quantum : Nat)
    (slot : BoundSlot) : BoundSlot :=
  if bound ≤ slot.bound then boundReholdSingle bound code quantum slot
  else slot

/-- General: a widening re-hold never changes the slot. -/
theorem boundReholdNarrow_refused_unchanged {slot : BoundSlot} {bound : Nat}
    {code : List Instr} {quantum : Nat} (h : slot.bound < bound) :
    boundReholdNarrow bound code quantum slot = slot := by
  unfold boundReholdNarrow
  exact ite_eq_right (by omega)

/-- General: a non-widening re-hold that succeeds at hold time
    issues the next generation. -/
theorem boundReholdNarrow_accepted_gen {slot : BoundSlot} {bound : Nat}
    {code : List Instr} {quantum : Nat} (hle : bound ≤ slot.bound)
    (hsome : (boundHold bound code quantum).isSome = true) :
    (boundReholdNarrow bound code quantum slot).gen = slot.gen + 1 := by
  have h1 : boundReholdNarrow bound code quantum slot
      = boundReholdSingle bound code quantum slot := by
    simp only [boundReholdNarrow, ite_eq_left hle]
  rw [h1]
  cases hb : boundHold bound code quantum with
  | none => simp [hb] at hsome
  | some h => simp only [boundReholdSingle, hb]

/-- Widening is refused: the 8 -> 20 re-hold leaves the slot
    exactly as it was (generation 1, stamp 8). -/
example : boundReholdNarrow 20 codeR12 3 slotR8 = slotR8 := by decide

/-- Re-holding at the SAME bound is not widening: accepted,
    generation 2, stamp still 8 -- and the checked resume still
    refuses the fit (3 + 9 = 12 > 8), so equality does not smuggle
    the program through either. -/
def slotR8same : BoundSlot := boundReholdNarrow 8 codeR12 3 slotR8

example : slotR8same.gen = 2 := by decide
example : slotR8same.bound = 8 := by decide
example : (boundResumeChecked slotR8same 2 8).1 = slotR8same := by decide
example : (boundResumeChecked slotR8same 2 8).2.isNone = true := by decide

/-- Narrowing preserves completion for programs fitting the
    narrower stamp: D re-held 20 -> 5 still completes to
    `[.int 10]` in 7 through the checked resume (1 + 2 = 3 ≤ 5). -/
def slotD20 : BoundSlot :=
  { held := boundHold 20 codeAdd 3, gen := 0, bound := 20,
    completions := 0, fuelUsed := 0 }

def slotD5 : BoundSlot := boundReholdNarrow 5 codeAdd 3 slotD20

example : slotD5.gen = 1 := by decide
example : slotD5.bound = 5 := by decide
example : boundDoneValue (boundResumeChecked slotD5 1 5).2
    = some ([.int 10], 7) := by decide

/-! ## Summary -/

/-- Widening overturns the stamp-8 admission decision (the same
    held work refused at 8 completes after re-stamping to 20),
    while the monotone-narrowing re-hold refuses the widening
    and preserves completion under narrowing. Model-level only --
    R83-1 / unverified item 99 stays OPEN until the narrowing
    condition (or the checked resume, or the identity binding)
    is promoted into the receiver with astra/Ren approval. -/
theorem wideningRehold106 :
    peakDepth codeR12 = 12 ∧
    partialTrap (execPartial 8 [] 23 codeR12 [])
      = some .stackOverflow ∧
    (boundResumeChecked slotR8 1 8).1 = slotR8 ∧
    (boundResumeChecked slotR8 1 8).2.isNone = true ∧
    boundDoneValue (boundResumeChecked slotR20 2 20).2
      = some ([.int 12], 23) ∧
    slotR20.held.map (·.stack) = slotR8.held.map (·.stack) ∧
    boundReholdNarrow 20 codeR12 3 slotR8 = slotR8 ∧
    boundDoneValue (boundResumeChecked slotD5 1 5).2
      = some ([.int 10], 7) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

#print axioms wideningRehold106
#print axioms boundReholdNarrow_refused_unchanged
#print axioms boundReholdNarrow_accepted_gen
