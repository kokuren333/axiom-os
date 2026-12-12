import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd

/-! Lane 2 round 72: a generation-stamped held-continuation model
    (astra t11 seq491; lane 3 round 69 R69-1).

    R69-1 (executed, minor): `resumeHeld` returns only a `Partial`
    and never consumes the held continuation, so the same history
    can be presented again and the same continuation re-executed
    (`tests/HeldContinuation.lean` + `tests/adversarial/
    Round69HeldTraceAttack.lean`). The fix direction in the
    lane-4 (114) prior-art mapping is one-shot continuations
    (Bruggeman et al., PLDI 1996) / linear use (Girard 1987): the
    receiver must record consumption.

    This file is the COMPARISON MODEL astra seq491 asks for, not the
    fix itself: the receiver keeps a generation-stamped slot. The
    first resume of the presented generation consumes the slot;
    a re-interrupt holds a fresh run and issues a NEW generation;
    re-presenting an OLD generation is refused and changes nothing
    (fuel, completion count, and generation are all unchanged).
    `genHold` / `genResume` are verbatim copies of
    `holdAfterQuantum` / `resumeHeld` from
    `tests/HeldContinuation.lean` (renamed; the receiver-owned
    provenance is unchanged), so the model compares against the
    same semantics the pins already fix.

    Scope: a test-side comparison model only. It does not change
    `src/` or `tests/HeldContinuation.lean`; promoting the
    generation stamp into the receiver is a follow-up, and
    guarantees covering parallel consumption or restart are
    UNCONFIRMED (astra seq491). No verifier or trust-boundary
    change. No new axiom: the pins are `decide`, the general
    theorem at most `[propext, Classical.choice, Quot.sound]`
    (checked in this round). `Partial` has no `DecidableEq`
    instance, so resume outcomes are pinned through matches and
    `Bool` projections, not through `Option Partial` equality.
    -/

open AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd

set_option maxRecDepth 10000

/-- A continuation the receiver itself holds (copy of
    `HeldContinuation`, same three fields). -/
structure GenHeld where
  code : List Instr
  stack : List Value
  used : Nat
deriving DecidableEq, Repr

/-- Suspend the receiver's own run of `code` after `quantum`
    instructions and hold the continuation (copy of
    `holdAfterQuantum`). -/
def genHold (maxStack : Nat) (code : List Instr)
    (quantum : Nat) : Option GenHeld :=
  match execPartial maxStack [] quantum code [] with
  | .suspended c s u => some ⟨c, s, u⟩
  | _ => none

/-- Resume the held continuation as-is (copy of `resumeHeld`). -/
def genResume (maxStack : Nat) (held : GenHeld) : Partial :=
  match execPartial maxStack [] held.code.length held.code held.stack with
  | .done s u => .done s (held.used + u)
  | .suspended c s u => .suspended c s (held.used + u)
  | .trapped t u => .trapped t (held.used + u)

/-- The receiver's generation-stamped slot: at most one held
    continuation, stamped with the generation that issued it, plus
    the counters the refusal must leave unchanged. -/
structure GenSlot where
  held : Option GenHeld
  gen : Nat
  completions : Nat
  fuelUsed : Nat
deriving DecidableEq, Repr

/-- Resume the presented generation `g`: accepted only if the slot
    holds a continuation AND `g` is the current generation.
    Acceptance consumes the slot and counts one completion and the
    resumed run's fuel; anything else leaves the slot unchanged
    and returns `none`. -/
def genResumeSlot (maxStack : Nat) (slot : GenSlot) (g : Nat) :
    GenSlot × Option Partial :=
  match slot.held with
  | none => (slot, none)
  | some h =>
    if g = slot.gen then
      let r := genResume maxStack h
      ({ held := none, gen := slot.gen,
         completions := slot.completions + 1,
         fuelUsed := slot.fuelUsed + r.used }, some r)
    else (slot, none)

/-- Re-interrupt: hold a fresh run at a quantum boundary and issue
    a NEW generation. Counters are untouched. -/
def genRehold (maxStack : Nat) (code : List Instr) (quantum : Nat)
    (slot : GenSlot) : GenSlot :=
  match genHold maxStack code quantum with
  | some h => { held := some h, gen := slot.gen + 1,
                completions := slot.completions, fuelUsed := slot.fuelUsed }
  | none => slot

/-- The starting slot: D (`codeAdd`, (1+2)+(3+4)) held at quantum 3,
    generation 0, nothing completed, no fuel used. -/
def slot0 : GenSlot :=
  { held := genHold 20 codeAdd 3, gen := 0, completions := 0, fuelUsed := 0 }

/-- The hold itself exists (D suspends at quantum 3 under bound 20). -/
example : slot0.held.isSome = true := by decide

/-- Project a resume outcome to its completion payload, if it
    completed: `(final stack, instructions used)`. `Partial` has no
    `DecidableEq` instance, so outcomes are pinned through this
    projection instead of through `Option Partial` equality. -/
def partialDoneValue : Option Partial → Option (List Value × Nat)
  | some (.done s u) => some (s, u)
  | _ => none

/-- The first resume of generation 0 is accepted and runs D to
    completion: `.done [.int 10]` in 7 instructions. -/
example : partialDoneValue (genResumeSlot 20 slot0 0).2
    = some ([.int 10], 7) := by decide

/-- The slot after that resume: consumed, one completion, 7 fuel. -/
example : (genResumeSlot 20 slot0 0).1.held = none := by decide
example : (genResumeSlot 20 slot0 0).1.completions = 1 := by decide
example : (genResumeSlot 20 slot0 0).1.fuelUsed = 7 := by decide
example : (genResumeSlot 20 slot0 0).1.gen = 0 := by decide

/-- R69-1, replay: presenting generation 0 again after it was
    consumed is refused AND leaves the slot unchanged — the
    counters do not move. -/
def slot1 : GenSlot := (genResumeSlot 20 slot0 0).1

example : (genResumeSlot 20 slot1 0).1 = slot1 := by decide
example : (genResumeSlot 20 slot1 0).2.isNone = true := by decide
example : (genResumeSlot 20 slot1 0).1.completions = 1 := by decide
example : (genResumeSlot 20 slot1 0).1.fuelUsed = 7 := by decide

/-- Re-interrupt issues generation 1; counters are untouched. -/
def slot2 : GenSlot := genRehold 20 codeAdd 3 slot1

example : slot2.gen = 1 := by decide
example : slot2.held.isSome = true := by decide
example : slot2.completions = 1 := by decide
example : slot2.fuelUsed = 7 := by decide

/-- The OLD generation is still refused after the re-interrupt,
    and the slot is unchanged. -/
example : (genResumeSlot 20 slot2 0).1 = slot2 := by decide
example : (genResumeSlot 20 slot2 0).2.isNone = true := by decide
example : (genResumeSlot 20 slot2 0).1.gen = 1 := by decide
example : (genResumeSlot 20 slot2 0).1.completions = 1 := by decide
example : (genResumeSlot 20 slot2 0).1.fuelUsed = 7 := by decide

/-- The NEW generation resumes and completes D again, counting a
    second completion and 7 more fuel (14 total). -/
example : partialDoneValue (genResumeSlot 20 slot2 1).2
    = some ([.int 10], 7) := by decide
example : (genResumeSlot 20 slot2 1).1.held = none := by decide
example : (genResumeSlot 20 slot2 1).1.completions = 2 := by decide
example : (genResumeSlot 20 slot2 1).1.fuelUsed = 14 := by decide

/-- General: a refused presentation never changes the slot.
    Refusal is exactly "no held continuation, or a stale
    generation". -/
theorem genResumeSlot_refused_unchanged {maxStack : Nat} {slot : GenSlot}
    {g : Nat} (h : slot.held = none ∨ g ≠ slot.gen) :
    (genResumeSlot maxStack slot g).1 = slot := by
  rcases h with h | h
  · simp [genResumeSlot, h]
  · cases hs : slot.held with
    | none => simp [genResumeSlot, hs]
    | some _ => simp [genResumeSlot, hs, h]

#print axioms genResumeSlot_refused_unchanged
