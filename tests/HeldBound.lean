import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd

/-! Lane 2 round 89: a bound-stamped held-continuation model
    (astra t11 seq491; lane 3 round 69 R69-2).

    R69-2 (executed, minor): `resumeHeld` takes `maxStack` as an
    argument and accepts any bound, so the held continuation does
    not record the bound it was suspended under; 'resumes to
    exactly the uninterrupted run' holds only when the resume
    bound agrees with the hold bound, and nothing links the two
    (lane 4 (114) prior-art mapping: seL4 MCS scheduling contexts
    carry their own budget/period, i.e. the bound belongs to the
    held object itself).

    This file is the COMPARISON MODEL astra seq491 asks for, not the
    fix itself: it extends the round-72 generation-stamped slot
    (`tests/HeldGeneration.lean`) with a bound stamp. The slot
    records the bound the continuation was held under; a resume
    must present BOTH the current generation AND the recorded
    bound. A wrong bound is refused and leaves the slot unchanged
    (fuel, completion count, generation, and bound are all
    unchanged); a re-interrupt records the NEW bound and issues a
    new generation. `boundHold` / `boundResume` are verbatim copies
    of `holdAfterQuantum` / `resumeHeld` from
    `tests/HeldContinuation.lean` (renamed).

    Scope: a test-side comparison model only. It does not change
    `src/` or `tests/HeldContinuation.lean`; promoting the bound
    stamp into the receiver is a follow-up, and guarantees covering
    parallel consumption or restart are UNCONFIRMED (astra seq491).
    No verifier or trust-boundary change. No new axiom: the pins
    are `decide`, the general theorem at most
    `[propext, Classical.choice, Quot.sound]` (checked in this
    round). `Partial` has no `DecidableEq` instance, so resume
    outcomes are pinned through matches and `Bool` projections,
    not through `Option Partial` equality.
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
    anything else leaves the slot unchanged and returns `none`. -/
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

/-- The hold itself exists, and the slot records bound 20. -/
example : bslot0.held.isSome = true := by decide
example : bslot0.bound = 20 := by decide

/-- Project a resume outcome to its completion payload, if it
    completed: `(final stack, instructions used)`. -/
def boundDoneValue : Option Partial → Option (List Value × Nat)
  | some (.done s u) => some (s, u)
  | _ => none

/-- The first resume of generation 0 with the recorded bound 20 is
    accepted and runs D to completion: `.done [.int 10]` in
    7 instructions. -/
example : boundDoneValue (boundResumeSlot 20 bslot0 0 20).2
    = some ([.int 10], 7) := by decide

/-- The slot after that resume: consumed, one completion, 7 fuel. -/
example : (boundResumeSlot 20 bslot0 0 20).1.held = none := by decide
example : (boundResumeSlot 20 bslot0 0 20).1.completions = 1 := by decide
example : (boundResumeSlot 20 bslot0 0 20).1.fuelUsed = 7 := by decide

/-- R69-2, wrong bound: presenting generation 0 with bound 8
    (the bound the round-69 attack pins use for the diverging
    resume) is refused AND leaves the slot unchanged — the
    counters, the generation, and the recorded bound do not move.
    The old un-stamped `resumeHeld` would have accepted any bound
    here. -/
def bslot1 : BoundSlot := (boundResumeSlot 20 bslot0 0 8).1

example : bslot1 = bslot0 := by decide
example : (boundResumeSlot 20 bslot0 0 8).2.isNone = true := by decide
example : (boundResumeSlot 20 bslot0 0 8).1.completions = 0 := by decide
example : (boundResumeSlot 20 bslot0 0 8).1.fuelUsed = 0 := by decide
example : (boundResumeSlot 20 bslot0 0 8).1.bound = 20 := by decide

/-- Re-interrupt under bound 8 issues generation 1 stamped with
    bound 8; counters are untouched. -/
def bslot2 : BoundSlot := boundRehold 8 codeAdd 3 8 bslot0

example : bslot2.gen = 1 := by decide
example : bslot2.bound = 8 := by decide
example : bslot2.held.isSome = true := by decide
example : bslot2.completions = 0 := by decide
example : bslot2.fuelUsed = 0 := by decide

/-- The OLD bound 20 is still refused after the re-interrupt to
    bound 8, and the slot is unchanged. -/
example : (boundResumeSlot 8 bslot2 1 20).1 = bslot2 := by decide
example : (boundResumeSlot 8 bslot2 1 20).2.isNone = true := by decide
example : (boundResumeSlot 8 bslot2 1 20).1.bound = 8 := by decide

/-- The NEW generation with the NEW bound resumes and completes D
    again (D's peak stack depth is 3 -- dot seq592's peak formula
    gives P(D) = 3, confirmed by `execPartial` trapping at bound 2
    and completing at bound 3 -- so bound 8 admits the same run),
    counting one completion and 7 fuel. -/
example : boundDoneValue (boundResumeSlot 8 bslot2 1 8).2
    = some ([.int 10], 7) := by decide
example : (boundResumeSlot 8 bslot2 1 8).1.held = none := by decide
example : (boundResumeSlot 8 bslot2 1 8).1.completions = 1 := by decide
example : (boundResumeSlot 8 bslot2 1 8).1.fuelUsed = 7 := by decide

/-- General: a refused presentation never changes the slot.
    Refusal is exactly "no held continuation, or a stale
    generation, or a wrong bound". -/
theorem boundResumeSlot_refused_unchanged {maxStack : Nat} {slot : BoundSlot}
    {g b : Nat}
    (h : slot.held = none ∨ g ≠ slot.gen ∨ b ≠ slot.bound) :
    (boundResumeSlot maxStack slot g b).1 = slot := by
  rcases h with h | h | h
  · simp [boundResumeSlot, h]
  · cases hs : slot.held with
    | none => simp [boundResumeSlot, hs]
    | some _ => simp [boundResumeSlot, hs, h]
  · cases hs : slot.held with
    | none => simp [boundResumeSlot, hs]
    | some _ =>
      by_cases hg : g = slot.gen
      · simp [boundResumeSlot, hs, hg, h]
      · simp [boundResumeSlot, hs, hg]

#print axioms boundResumeSlot_refused_unchanged
