import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd
import AxiomProofs.CompileDepthTail

/-! Lane 2 round 104: code-identity binding at re-hold (lane 3 round 90,
    R90-1, `tests/adversarial/Round90ReholdSubstitutionAttack.lean`).

    The hole: round 100's `boundReholdSingle` closes the hold/stamp
    split (one bound runs the hold and stamps the slot), but it takes
    the re-held `code` as a free caller parameter and re-runs it from
    scratch, discarding whatever the slot held. Re-holding
    `[.pushInt 7, .pushInt 8]` at quantum 1 into the D slot issues
    generation 2 stamped 20 and replaces the held code; the checked
    resume accepts it (1 + peakDepth `[.pushInt 8]` = 2 ≤ 20) and
    completes to `[.int 8, .int 7]` -- a value D could never produce.
    The stack-fit check never claimed code identity, only stack fit.

    The fix, modelled here (comparison-model only): bind the slot to
    a code identity at the FIRST hold and never change it afterwards.
    `IdSlot` extends round 100's `BoundSlot` with `codeId`, the
    authenticated code. `idRehold` records the presented code as the
    identity when the slot has none yet, and afterwards accepts a
    re-hold only when the presented code EQUALS the recorded
    identity; anything else leaves the slot unchanged. The resume
    (`idResumeChecked`, round 100's checked resume adapted to
    `IdSlot`) takes no code parameter at all -- it runs only the
    held continuation, which by the suffix invariant below is always
    a suffix of the recorded identity.

    Scope: a test-side comparison model only, extending round 100's
    `tests/HeldBoundResumeCheck.lean` and lane 3's R90-1 attack file.
    It does not change `src/` or any existing file; promoting the
    binding into the receiver is a follow-up needing astra/Ren
    approval, and R83-1 / R90-1 / unverified item 99 stays OPEN until
    then. Bound WIDENING on re-hold is still permitted by `idRehold`
    -- the binding closes code substitution, not the widening
    question, whose safety is UNEXAMINED (lane 4 (132) §4 (b)).
    Guarantees covering parallel consumption or restart are
    UNCONFIRMED (astra seq491). No verifier or trust-boundary change.
    No new axiom: the pins are `decide` / `rfl`, the general theorems
    at most `[propext, Classical.choice, Quot.sound]` (checked in
    this round). The `BoundHeld` / `boundHold` / `boundResume` /
    `BoundSlot` / `boundResumeChecked` / `boundDoneValue` /
    `boundReholdSingle` / `slotEmpty20` / `bslotSingle` definitions
    are verbatim copies (renamed nothing) from
    `tests/HeldBoundResumeCheck.lean` and
    `tests/adversarial/Round90ReholdSubstitutionAttack.lean` -- test
    files run standalone and cannot import each other.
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

/-- Resume with the stack re-validated against the stamp: accept
    only if the slot holds a continuation AND `g` is the current
    generation AND `b` is the recorded bound AND the held
    continuation fits the stamp,
    `(h.stack.length : Int) + peakDepth h.code ≤ slot.bound`.
    The execution bound is the recorded bound. Any refusal leaves
    the slot unchanged and returns `none`. (Copy of round 100's
    `boundResumeChecked`.) -/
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
    completed: `(final stack, instructions used)`. -/
def boundDoneValue : Option Partial → Option (List Value × Nat)
  | some (.done s u) => some (s, u)
  | _ => none

/-- Re-hold with ONE bound used both to run the hold and to stamp
    the slot, so the hold/stamp split cannot be written down.
    Counters are untouched; a hold that traps leaves the slot
    unchanged. (Copy of round 100's `boundReholdSingle`.) -/
def boundReholdSingle (bound : Nat) (code : List Instr) (quantum : Nat)
    (slot : BoundSlot) : BoundSlot :=
  match boundHold bound code quantum with
  | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                completions := slot.completions, fuelUsed := slot.fuelUsed }
  | none => slot

/-- An empty slot to re-hold into. -/
def slotEmpty20 : BoundSlot :=
  { held := none, gen := 0, bound := 20, completions := 0, fuelUsed := 0 }

/-- D re-held under one bound 20: generation 1, stamped 20, holding
    the quantum-3 continuation. -/
def bslotSingle : BoundSlot := boundReholdSingle 20 codeAdd 3 slotEmpty20

/-- The substitute program: two pushes, held at quantum 1. -/
def substCode : List Instr := [.pushInt 7, .pushInt 8]

/-- Re-holding the substitute into the D slot: generation 2, still
    stamped 20, holding the substitute remainder. -/
def bslotSubst : BoundSlot := boundReholdSingle 20 substCode 1 bslotSingle

/-! ## Baseline: the R90-1 substitution, re-pinned -/

/-- The unchecked-by-identity re-hold substitutes the code, and the
    checked resume completes the substitute to a value D could never
    produce (lane 3 round 90's pin, re-pinned here as the baseline
    the binding fixes). -/
example : bslotSubst.gen = 2 := by decide
example : bslotSubst.held.map (·.code) = some [.pushInt 8] := by decide
example : boundDoneValue (boundResumeChecked bslotSubst 2 20).2
    = some ([.int 8, .int 7], 2) := by decide

/-! ## The identity-bound slot -/

/-- A slot bound to a code identity: `codeId` is the authenticated
    code, set at the first hold and never changed by any re-hold.
    The resume path reads the held continuation only; no caller
    code parameter exists on it. -/
structure IdSlot where
  held : Option BoundHeld
  gen : Nat
  bound : Nat
  completions : Nat
  fuelUsed : Nat
  codeId : Option (List Instr)
deriving DecidableEq, Repr

/-- An empty identity-bound slot: no continuation, no identity yet. -/
def idEmpty20 : IdSlot :=
  { held := none, gen := 0, bound := 20, completions := 0, fuelUsed := 0,
    codeId := none }

/-- Identity-bound re-hold: if the slot has no identity yet, the
    presented code becomes the identity (first hold); if it has one,
    the presented code must EQUAL it, else the slot is left
    unchanged. A hold that traps leaves the slot unchanged. The
    identity is never rewritten. -/
def idRehold (bound : Nat) (code : List Instr) (quantum : Nat)
    (slot : IdSlot) : IdSlot :=
  match slot.codeId with
  | none =>
    match boundHold bound code quantum with
    | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                  completions := slot.completions, fuelUsed := slot.fuelUsed,
                  codeId := some code }
    | none => slot
  | some c =>
    if code = c then
      match boundHold bound code quantum with
      | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                    completions := slot.completions, fuelUsed := slot.fuelUsed,
                    codeId := slot.codeId }
      | none => slot
    else slot

/-- Identity-bound checked resume: round 100's checked resume on an
    `IdSlot`, preserving the code identity on acceptance. It takes
    no code parameter -- only the held continuation runs. -/
def idResumeChecked (slot : IdSlot) (g b : Nat) :
    IdSlot × Option Partial :=
  match slot.held with
  | none => (slot, none)
  | some h =>
    if g = slot.gen then
      if b = slot.bound then
        if (h.stack.length : Int) + peakDepth h.code ≤ (slot.bound : Int) then
          let r := boundResume slot.bound h
          ({ held := none, gen := slot.gen, bound := slot.bound,
             completions := slot.completions + 1,
             fuelUsed := slot.fuelUsed + r.used,
             codeId := slot.codeId }, some r)
        else (slot, none)
      else (slot, none)
    else (slot, none)

/-- D held under one bound 20: generation 1, stamped 20, identity
    bound to `codeAdd`, holding the quantum-3 continuation. -/
def idSlotD : IdSlot := idRehold 20 codeAdd 3 idEmpty20

example : idSlotD.gen = 1 := by decide
example : idSlotD.bound = 20 := by decide
example : idSlotD.codeId = some codeAdd := by decide
example : idSlotD.held.map (·.code.length) = some 4 := by decide
example : idSlotD.held.map (·.stack) = some [.int 3] := by decide

/-- The substitution is REFUSED: re-holding `[.pushInt 7,
    .pushInt 8]` into the D-bound slot leaves the slot exactly
    unchanged -- same generation, same held D remainder, same
    identity. No substitute value can be smuggled in. -/
example : idRehold 20 substCode 1 idSlotD = idSlotD := by decide

/-- The same-code re-hold is accepted: generation 2, identity still
    `codeAdd`, D remainder held again. -/
def idSlotD2 : IdSlot := idRehold 20 codeAdd 3 idSlotD

example : idSlotD2.gen = 2 := by decide
example : idSlotD2.bound = 20 := by decide
example : idSlotD2.codeId = some codeAdd := by decide
example : idSlotD2.held.map (·.code.length) = some 4 := by decide
example : idSlotD2.held.map (·.stack) = some [.int 3] := by decide

/-- D still completes through the identity-bound checked resume to
    10 in 7 instructions, and the identity survives the completion. -/
example : boundDoneValue (idResumeChecked idSlotD 1 20).2
    = some ([.int 10], 7) := by decide
example : boundDoneValue (idResumeChecked idSlotD2 2 20).2
    = some ([.int 10], 7) := by decide
example : (idResumeChecked idSlotD 1 20).1.codeId = some codeAdd := by decide
example : (idResumeChecked idSlotD 1 20).1.completions = 1 := by decide

/-- First hold binds the identity the other way round: a slot first
    bound to the substitute refuses D afterwards. -/
def idSlotSubst : IdSlot := idRehold 20 substCode 1 idEmpty20

example : idSlotSubst.codeId = some substCode := by decide
example : idRehold 20 codeAdd 3 idSlotSubst = idSlotSubst := by decide
example : boundDoneValue (idResumeChecked idSlotSubst 1 20).2
    = some ([.int 8, .int 7], 2) := by decide

/-! ## General theorems -/

/-- A re-hold presenting code different from the recorded identity
    never changes the slot. -/
theorem idRehold_refused_unchanged {slot : IdSlot} {c code : List Instr}
    {bound q : Nat} (hid : slot.codeId = some c) (hne : code ≠ c) :
    idRehold bound code q slot = slot := by
  simp [idRehold, hid, hne]

/-- A re-hold never changes an already-recorded identity -- it is
    set at most once, at the first hold, and is immutable
    afterwards. (When the slot has no identity yet, the first hold
    binds it; see the `idSlotD.codeId` pin above.) -/
theorem idRehold_codeId_some_unchanged {slot : IdSlot} {c code : List Instr}
    {bound q : Nat} (hid : slot.codeId = some c) :
    (idRehold bound code q slot).codeId = some c := by
  have h : idRehold bound code q slot =
      if code = c then
        match boundHold bound code q with
        | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                      completions := slot.completions, fuelUsed := slot.fuelUsed,
                      codeId := slot.codeId }
        | none => slot
      else slot := by simp [idRehold, hid]
  rw [h]
  by_cases hcode : code = c
  · rw [ite_eq_left hcode]
    cases hb : boundHold bound code q with
    | none => exact hid
    | some _ => exact hid
  · rw [ite_eq_right hcode]
    exact hid

/-- One-step suffix invariant: if every continuation the slot holds
    is a suffix of the recorded identity `c`, then so is every
    continuation held after one identity-bound re-hold. The fresh
    hold case uses `Kernel.execPartial_suspended_suffix` (a suspended
    remainder is a suffix of the run code, and the run code equals
    the identity by the acceptance check). -/
theorem idRehold_held_suffix {slot : IdSlot} {c code : List Instr}
    {bound q : Nat} (hid : slot.codeId = some c)
    (hsuf : ∀ h : BoundHeld, slot.held = some h →
      ∃ pre, pre ++ h.code = c)
    {h' : BoundHeld} (hh' : (idRehold bound code q slot).held = some h') :
    ∃ pre, pre ++ h'.code = c := by
  by_cases hcode : code = c
  · have hid' : idRehold bound code q slot =
        match boundHold bound code q with
        | some h => { held := some h, gen := slot.gen + 1, bound := bound,
                      completions := slot.completions, fuelUsed := slot.fuelUsed,
                      codeId := slot.codeId }
        | none => slot := by simp [idRehold, hid, hcode]
    rw [hid'] at hh'
    cases hb : boundHold bound code q with
    | none => simp [hb] at hh'; exact hsuf h' hh'
    | some h2 =>
      simp only [hb, Option.some.injEq] at hh'
      subst hh'
      unfold boundHold at hb
      cases he : execPartial bound [] q code [] with
      | suspended rest s' u =>
        simp only [he, Option.some.injEq] at hb
        obtain ⟨pre, hpre, -⟩ :=
          execPartial_suspended_suffix bound [] q code [] rest s' u he
        subst hb
        exact ⟨pre, hcode ▸ hpre⟩
      | done _ _ => simp [he] at hb
      | trapped _ _ => simp [he] at hb
  · have hid' : idRehold bound code q slot = slot := by
      simp [idRehold, hid, hcode]
    rw [hid'] at hh'
    exact hsuf h' hh'

#print axioms idRehold_refused_unchanged
#print axioms idRehold_codeId_some_unchanged
#print axioms idRehold_held_suffix

/-! ## Summary -/

/-- The R90-1 substitution completes through the old single-bound
    re-hold but is refused unchanged by the identity-bound re-hold,
    while D still completes through the identity-bound checked
    resume; a same-code re-hold is accepted and completes the same
    way. Model-level fix only -- R83-1 / R90-1 / unverified item 99
    stays OPEN until the binding is promoted into the receiver with
    astra/Ren approval. -/
theorem codeIdentityRehold104 :
    boundDoneValue (boundResumeChecked bslotSubst 2 20).2
      = some ([.int 8, .int 7], 2) ∧
    idRehold 20 substCode 1 idSlotD = idSlotD ∧
    idSlotD.codeId = some codeAdd ∧
    boundDoneValue (idResumeChecked idSlotD 1 20).2
      = some ([.int 10], 7) ∧
    boundDoneValue (idResumeChecked idSlotD2 2 20).2
      = some ([.int 10], 7) ∧
    idRehold 20 codeAdd 3 idSlotSubst = idSlotSubst := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms codeIdentityRehold104
