import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd

/-! Lane 2 round 91: the two-stage acceptance condition for promoting
    the R69-2 bound stamp from comparison model to receiver
    (dot t11 seq586, post 950; lane 4 seq588 agrees).

    Dot's condition, restated: (stage 1) the resume's execution
    bound must be the bound recorded at hold time, decided from the
    checked held state itself -- not a caller-supplied parameter;
    (stage 2) the interrupted-then-resumed run at that bound must
    agree with the uninterrupted run at the same bound. The two
    stages are recorded separately, so "stamp checked" and
    "execution confirmed" are different stages.

    The gap stage 1 closes, pinned below: in round 89's
    `boundResumeSlot`, the stamp check (`g = slot.gen`,
    `b = slot.bound`) and the execution bound (`maxStack`
    argument) are separate parameters -- a caller can present the
    recorded bound 20 while the VM actually runs under bound 8,
    and the resume is still accepted. This file's
    `boundResumeFromSlot` removes the parameter: the execution
    bound IS `slot.bound`, so no caller can supply a different
    one. `boundResumeFromSlot_accepted_uses_slot_bound` states
    this as a theorem.

    Stage 2 is pinned on D (`codeAdd`, (1+2)+(3+4)) at bounds 20
    and 8: the interrupted-then-resumed run agrees with the
    uninterrupted `execPartial` run at the same bound, same final
    stack and same instruction count. The R69-2 diverging example
    (resume under bound 1 traps at instruction 4 while the
    uninterrupted run under bound 1 traps at instruction 2) cannot
    arise through the slot path: presenting bound 1 against the
    recorded bound 20 is refused and the slot is unchanged.

    Bound widening on re-hold (lane 4 (132) §4 (b)): `boundRehold`
    accepts a wider bound and issues a new generation stamped with
    it. The model PERMITS widening (8 -> 20 is pinned below); whether
    widening is SAFE is UNEXAMINED and stays an open question --
    the two-stage condition constrains the resume to use the
    recorded bound, but it does not constrain what bound a
    re-hold may record. This is a new open sub-question of R69-2.

    Scope: a test-side comparison model only, extending round 89's
    `tests/HeldBound.lean`. It does not change `src/` or
    `tests/HeldBound.lean`; promoting the stamp into the receiver
    is a follow-up, and guarantees covering parallel consumption
    or restart are UNCONFIRMED (astra seq491). No verifier or
    trust-boundary change. No new axiom: the pins are `decide` /
    `rfl`, the general theorems at most
    `[propext, Classical.choice, Quot.sound]` (checked in this
    round). `Partial` has no `DecidableEq` instance, so resume
    outcomes are pinned through matches and `Bool` projections,
    not through `Option Partial` equality. The `BoundHeld` /
    `BoundSlot` / `boundHold` / `boundResume` / `boundResumeSlot` /
    `boundRehold` / `bslot0` / `bslot2` / `boundDoneValue`
    definitions are verbatim copies (renamed nothing) from
    `tests/HeldBound.lean` -- test files run standalone and cannot
    import each other.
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

/-! ## The gap stage 1 closes -/

/-- Round 89's `boundResumeSlot` accepts a resume whose presented
    bound is the recorded 20 while the VM actually runs under a
    caller-supplied bound 8: the stamp check and the execution
    bound are separate parameters. D completes to 10 in 7
    instructions either way (its peak stack depth is 3 -- dot
    seq592's peak formula gives P(D) = 3, confirmed here by
    `execPartial` trapping at bound 2 and completing at bound 3 --
    so bounds 8 and 20 both admit the run), so the outcome hides
    the mismatch -- only the mechanism differs. -/
example : boundDoneValue (boundResumeSlot 8 bslot0 0 20).2
    = some ([.int 10], 7) := by decide
example : (boundResumeSlot 8 bslot0 0 20).1.held = none := by decide
example : (boundResumeSlot 8 bslot0 0 20).1.completions = 1 := by decide

/-- D's peak stack depth is 3, not 2 (dot seq592's peak formula
    gives P(D) = 3): bound 2 traps at instruction 5, bound 3
    completes. This corrects the round-89 comment (and this file's
    first draft) that said D's depth never exceeds 2. No pin is
    affected -- every bound used here (8, 20) is above 3. -/
example : execPartial 2 [] 7 codeAdd [] = .trapped .stackOverflow 5 := rfl
example : execPartial 3 [] 7 codeAdd [] = .done [.int 10] 7 := rfl

/-! ## Stage 1: the execution bound comes from the slot -/

/-- Stage 1 on D: the slot-derived resume completes D to
    `.done [.int 10]` in 7 instructions, consumes the slot, counts
    one completion and 7 fuel. -/
example : boundDoneValue (boundResumeFromSlot bslot0 0 20).2
    = some ([.int 10], 7) := by decide
example : (boundResumeFromSlot bslot0 0 20).1.held = none := by decide
example : (boundResumeFromSlot bslot0 0 20).1.completions = 1 := by decide
example : (boundResumeFromSlot bslot0 0 20).1.fuelUsed = 7 := by decide

/-- A wrong bound is still refused and the slot is unchanged. -/
example : (boundResumeFromSlot bslot0 0 8).1 = bslot0 := by decide
example : (boundResumeFromSlot bslot0 0 8).2.isNone = true := by decide

/-- The R69-2 diverging bound: resuming under bound 1 is the case
    where the old un-stamped `resumeHeld` traps at instruction 4
    while the uninterrupted run under bound 1 traps at instruction
    2. Through the slot path that resume is refused (bound 1 is
    not the recorded 20) and the slot is unchanged, so the
    divergence cannot arise here. -/
example : (boundResumeFromSlot bslot0 0 1).1 = bslot0 := by decide
example : (boundResumeFromSlot bslot0 0 1).2.isNone = true := by decide

/-- General (proved direction only): a refused presentation never
    changes the slot. The converse (unchanged => one of the three
    refusal conditions) is NOT proved here -- it is semantically
    true (acceptance always adds one completion) but unproved,
    as lane 4 (132) §1 corrected for round 89. -/
theorem boundResumeFromSlot_refused_unchanged {slot : BoundSlot}
    {g b : Nat}
    (h : slot.held = none ∨ g ≠ slot.gen ∨ b ≠ slot.bound) :
    (boundResumeFromSlot slot g b).1 = slot := by
  rcases h with h | h | h
  · simp [boundResumeFromSlot, h]
  · cases hs : slot.held with
    | none => simp [boundResumeFromSlot, hs]
    | some _ => simp [boundResumeFromSlot, hs, h]
  · cases hs : slot.held with
    | none => simp [boundResumeFromSlot, hs]
    | some _ =>
      by_cases hg : g = slot.gen
      · simp [boundResumeFromSlot, hs, hg, h]
      · simp [boundResumeFromSlot, hs, hg]

/-- General: an accepted slot-derived resume runs exactly
    `boundResume slot.bound h` -- the execution bound is the
    recorded bound, by construction. There is no parameter through
    which a caller could supply a different execution bound. -/
theorem boundResumeFromSlot_accepted_uses_slot_bound {slot : BoundSlot}
    {g b : Nat} {h : BoundHeld}
    (hh : slot.held = some h) (hg : g = slot.gen)
    (hb : b = slot.bound) :
    (boundResumeFromSlot slot g b).2
      = some (boundResume slot.bound h) := by
  simp [boundResumeFromSlot, hh, hg, hb]

#print axioms boundResumeFromSlot_refused_unchanged
#print axioms boundResumeFromSlot_accepted_uses_slot_bound

/-! ## Stage 2: agreement with the uninterrupted run -/

/-- The uninterrupted reference: D run whole at bound 20, fuel 7,
    completes to `.done [.int 10] 7`. -/
example : execPartial 20 [] 7 codeAdd [] = .done [.int 10] 7 := rfl

/-- Stage 2 at bound 20: the slot-derived resume's outcome is the
    uninterrupted run's outcome -- same final stack, same
    instruction count. -/
example : boundDoneValue (boundResumeFromSlot bslot0 0 20).2
    = some ([.int 10], 7) := by decide
example : (boundResumeFromSlot bslot0 0 20).1.fuelUsed = 7 := by decide

/-- Stage 2 at bound 8 (after re-hold under 8): the same agreement
    holds at the re-stamped bound. -/
example : execPartial 8 [] 7 codeAdd [] = .done [.int 10] 7 := rfl
example : boundDoneValue (boundResumeFromSlot bslot2 1 8).2
    = some ([.int 10], 7) := by decide
example : (boundResumeFromSlot bslot2 1 8).1.fuelUsed = 7 := by decide

/-! ## Bound widening on re-hold: permitted, safety unexamined -/

/-- Re-hold under a WIDER bound (8 -> 20) is accepted by the
    model: generation 2 is issued, stamped with bound 20, counters
    untouched. The two-stage condition does not constrain what
    bound a re-hold may record -- only that a resume uses the
    recorded one. Whether widening is safe is UNEXAMINED (lane 4
    (132) §4 (b)); this pin records the permission, not a safety
    verdict. -/
def bslot3 : BoundSlot := boundRehold 20 codeAdd 3 20 bslot2

example : bslot3.gen = 2 := by decide
example : bslot3.bound = 20 := by decide
example : bslot3.held.isSome = true := by decide
example : bslot3.completions = 0 := by decide
example : bslot3.fuelUsed = 0 := by decide

/-- The old generation / old bound is refused after the widening
    re-hold, and the slot is unchanged. -/
example : (boundResumeFromSlot bslot3 1 8).1 = bslot3 := by decide
example : (boundResumeFromSlot bslot3 1 8).2.isNone = true := by decide

/-- The widened generation resumes and completes D again. -/
example : boundDoneValue (boundResumeFromSlot bslot3 2 20).2
    = some ([.int 10], 7) := by decide
example : (boundResumeFromSlot bslot3 2 20).1.completions = 1 := by decide
