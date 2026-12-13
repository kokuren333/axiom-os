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

/- Re-hold under a narrower bound can discard the only resumable slot.
   Compare unconditional replacement, a post-suspension fit check and
   a preflight peak check. This sequential model proves accounting and
   at-most-once completion, not progress or product integration. -/
namespace ReholdAudit
open AxiomLang
set_option maxHeartbeats 4000000
inductive Mode | any | post | pre deriving DecidableEq
structure S where
  h : Option BoundHeld := none
  g : Nat := 0
  b : Nat := 9
  closed : Bool := false
  deriving DecidableEq

def fit (h : BoundHeld) (b : Nat) :=
  decide ((h.stack.length : Int) + peakDepth h.code ≤ b)
def Good (c : List Instr) (s : S) :=
  ∀ h, s.h = some h → fit h s.b = true ∧
    boundHold s.b c h.used = some h

structure Out where
  s : S
  why : String
  u : Nat := 0
  deriving DecidableEq

def run (m : Mode) (c : List Instr) (s : S) (b q : Nat) : Out :=
  match execPartial b [] q c [] with
  | .done _ u => ⟨{s with h := none, closed := true},"done",u⟩
  | .trapped _ u => ⟨s,"trap",u⟩
  | .suspended r a u =>
    let h : BoundHeld := ⟨r,a,u⟩
    if m = .post ∧ fit h b = false then ⟨s,"unfit",u⟩
    else ⟨⟨some h,s.g+1,b,false⟩,"held",u⟩

def req (m : Mode) (c : List Instr) (s : S)
    (fuel g b : Nat) (op : Option (List Instr × Nat)) : Out :=
  if s.closed then ⟨s,"closed",0⟩
  else if g ≠ s.g then ⟨s,"stale",0⟩
  else match op with
  | some (d,q) =>
    if d ≠ c then ⟨s,"code",0⟩
    else if b > s.b then ⟨s,"wide",0⟩
    else if q > fuel then ⟨s,"budget",0⟩
    else if m = .pre ∧ peakDepth c > (b : Int) then
      ⟨s,"peak",0⟩
    else run m c s b q
  | none =>
    match s.h with
    | none => ⟨s,"empty",0⟩
    | some h =>
      if b ≠ s.b then ⟨s,"stamp",0⟩
      else if !fit h b then ⟨s,"fit",0⟩
      else if h.code.length > fuel then ⟨s,"budget",0⟩
      else match execPartial b [] h.code.length h.code h.stack with
      | .done _ u =>
        ⟨{s with h := none, closed := true},"done",u⟩
      | .trapped _ u => ⟨s,"trap",u⟩
      | .suspended _ _ u => ⟨s,"short",u⟩

theorem exactQ (b q : Nat) (c : List Instr) (a : List Value) :
    ∀ r t u, execPartial b [] q c a = .suspended r t u →
      u = q := by
  induction q generalizing c a with
  | zero => cases c <;> simp [execPartial]
  | succ q ih =>
    cases c with
    | nil => simp [execPartial]
    | cons i c =>
      intro r t u e
      rw [execPartial] at e
      split at e
      · contradiction
      · split at e <;> try contradiction
        rename_i _ k
        cases e
        exact congrArg Nat.succ (ih c _ _ _ _ k)

def Safe (c : List Instr) (s : S) (f : Nat) (o : Out) :=
  Good c o.s ∧ o.s.b ≤ s.b ∧ f - o.u + o.u = f ∧
  (o.why = "done" ↔ o.s.closed = true ∧ s.closed = false) ∧
  (s.closed = true → o.s = s ∧ o.u = 0)

theorem holdSafe (c s f b q) (ok : Good c s)
    (live : s.closed = false) (le : b ≤ s.b) (hq : q ≤ f) :
    Safe c s f (run .post c s b q) := by
  have hu := Nat.le_trans (execPartial_used_le b [] q c []) hq
  unfold run
  split <;> rename_i e <;> rw [e] at hu <;>
    simp only [Partial.used] at hu
  · simp [Safe, Good, live, Nat.sub_add_cancel hu]
  · simp [Safe, ok, live, Nat.sub_add_cancel hu]
  · have eq := exactQ b q c [] _ _ _ e
    subst q
    dsimp
    split
    · simp [Safe, ok, live, Nat.sub_add_cancel hu]
    · rename_i hf
      simp at hf
      simp [Safe, Good, le, live, Nat.sub_add_cancel hu,
        hf, boundHold, e]

theorem safe (c s f g b op) (ok : Good c s) :
    Safe c s f (req .post c s f g b op) := by
  unfold req
  split
  · simp [Safe, ok]
  · rename_i hl
    simp at hl
    split
    · simp [Safe, ok]
    · split
      · split
        · simp [Safe, ok]
        · split
          · simp [Safe, ok]
          · split
            · simp [Safe, ok]
            · simp only [reduceCtorEq, false_and, ↓reduceIte]
              apply holdSafe _ _ _ _ _ ok hl <;> omega
      · split
        · simp [Safe, ok]
        · rename_i h _
          split
          · simp [Safe, ok]
          · split
            · simp [Safe, ok]
            · split
              · simp [Safe, ok]
              · have hu := Nat.le_trans
                  (execPartial_used_le b [] h.code.length
                    h.code h.stack)
                  (show h.code.length ≤ f by omega)
                split <;> rename_i e <;> rw [e] at hu <;>
                  simp only [Partial.used] at hu
                · simp [Safe, Good, hl, Nat.sub_add_cancel hu]
                all_goals
                  simp [Safe, ok, hl, Nat.sub_add_cancel hu]
#print axioms safe

abbrev Request := Nat × Nat × Option (List Instr × Nat)
def totals (c : List Instr) (s : S) (f : Nat) :
    List Request → Nat × Nat × Nat
  | [] => (f,0,0)
  | (g,b,x)::xs =>
    let o := req .post c s f g b x
    let t := totals c o.s (f-o.u) xs
    (t.1,t.2.1+o.u,t.2.2 + if o.why = "done" then 1 else 0)

theorem many (c s f xs) (ok : Good c s) :
    let t := totals c s f xs
    t.1+t.2.1 = f ∧ t.2.2 + s.closed.toNat ≤ 1 := by
  induction xs generalizing s f with
  | nil => cases e : s.closed <;> simp [totals]
  | cons x xs ih =>
    obtain ⟨g,b,x⟩ := x
    generalize e : req .post c s f g b x = o
    have h := safe c s f g b x ok
    rw [e] at h
    obtain ⟨v,_,pay,d,z⟩ := h
    have a := ih o.s (f-o.u) v
    simp only [totals,e]
    split
    · rename_i he
      obtain ⟨l,r⟩ := d.mp he
      simp [l] at a
      simp [r]
      omega
    · cases k : s.closed
      · simp
        omega
      · rw [(z k).1] at a
        simp [k] at a
        simp
        rw [(z k).1]
        omega
#print axioms many

def raw : Raw := .add (.litInt 0) (.litInt 3)
def C : List Instr := [.pushInt 0,.pushInt 3,.add]
def entry : Bool := Id.run do
  let some bs := sessionBootRaw raw | return false
  let [p] := bs.rs.st.ready | return false
  let (st,u) := runBootSession 1 1 3 bs
  let [r] := st.ready | return false
  let a := boundReholdNarrow 9 p.code 1 ⟨none,0,9,0,0⟩
  let y := boundReholdNarrow 1 p.code 1 a
  let h : BoundHeld := ⟨r.code,r.stack,u⟩
  return decide (raw.weight = 6 ∧ p.code = C ∧ p.maxStack = 9 ∧
    p.env = [] ∧ p.stack = [] ∧ h = ⟨C.drop 1,[.int 0],1⟩ ∧
    a = ⟨some h,1,9,0,0⟩ ∧ y = ⟨some h,2,1,0,0⟩ ∧
    boundReholdNarrow 1 C 2 a = a ∧
    boundDoneValue (boundResumeChecked a 1 9).2 =
      some ([.int 3],3) ∧
    peakDepth h.code = 1 ∧ peakDepth C = 2) &&
    (boundResumeChecked y 2 1).2.isNone &&
    (boundResumeChecked y 1 9).2.isNone

theorem actual : entry = true := by decide
example : execPartial 1 [] 2 C [] =
    .trapped .stackOverflow 2 := by rfl
example : execPartial 2 [] 3 C [] =
    .done [.int 3] 3 := by rfl
example : step 1 [] (.pushInt 3) [.int 0] =
    .error .stackOverflow := by rfl

def H (g b q : Nat) : Request := (g,b,some (C,q))
def R (g b : Nat) : Request := (g,b,none)
abbrev Row := String × Nat × Nat × Nat × Bool
def rows (m : Mode) (s : S) (f : Nat) :
    List Request → List Row
  | [] => []
  | (g,b,x)::xs =>
    let o := req m C s f g b x
    (o.why,o.u,o.s.g,o.s.b,o.s.closed) ::
      rows m o.s (f-o.u) xs

def start := (req .post C {} 1 0 9 (some (C,1))).s
def old (w : String) (u : Nat := 0) : Row := (w,u,1,9,false)
def finish : Row := ("done",2,1,9,true)
def trial (m : Mode) (q f : Nat) :=
  rows m start f [H 1 1 q,R 2 1,R 1 9]

set_option synthInstance.maxSize 4096

theorem matrix :
    rows .post {} 1 [H 0 9 1] = [old "held" 1] ∧
    trial .any 1 3 =
      [("held",1,2,1,false),("fit",0,2,1,false),
       ("stale",0,2,1,false)] ∧
    trial .post 1 3 = [old "unfit" 1,old "stale" 0,finish] ∧
    trial .post 2 4 = [old "trap" 2,old "stale" 0,finish] ∧
    trial .any 2 4 = trial .post 2 4 ∧
    trial .pre 1 2 = [old "peak" 0,old "stale" 0,finish] ∧
    trial .pre 2 2 = trial .pre 1 2 ∧
    trial .post 1 2 =
      [old "unfit" 1,old "stale" 0,old "budget" 0] ∧
    trial .post 2 1 =
      [old "budget" 0,old "stale" 0,old "budget" 0] ∧
    trial .post 0 2 = [old "unfit" 0,old "stale" 0,finish] ∧
    trial .any 0 2 =
      [("held",0,2,1,false),("fit",0,2,1,false),
       ("stale",0,2,1,false)] ∧
    trial .pre 0 2 = trial .pre 1 2 := by decide

def controls (m : Mode) : Bool :=
  decide (rows m start 3 [H 1 2 1,R 1 9,R 2 2] =
    [("held",1,2,2,false),("stale",0,2,2,false),
     ("done",2,2,2,true)] ∧
    rows m start 3 [H 1 2 2,H 2 3 1,R 2 9,R 2 2] =
    [("held",2,2,2,false),("wide",0,2,2,false),
     ("stamp",0,2,2,false),("done",1,2,2,true)] ∧
    rows m start 3 [H 1 2 3,R 1 9,H 1 9 1] =
    [("done",3,1,9,true),("closed",0,1,9,true),
     ("closed",0,1,9,true)] ∧
    rows m start 2 [H 1 2 0,H 2 2 0,R 3 2] =
    [("held",0,2,2,false),("held",0,3,2,false),
     ("budget",0,3,2,false)] ∧
    rows m start 2
      [(1,2,some ([.pushInt 3,.pushInt 0,.add],1)),R 1 9] =
    [old "code" 0,finish])

example : [Mode.any,.post,.pre].all controls = true := by decide

def bad : List Instr := [.pushInt 0,.add]
example :
    let t := req .post bad {} 1 0 2 (some (bad,1))
    t.why = "held" ∧
      (req .post bad t.s 1 1 2 none).why = "trap" := by decide

example : execPartial 2 [] 1 [.add] [.int 0] =
    .trapped .stackUnderflow 1 := by rfl

def capped (n f : Nat) (xs : List Request) :=
  rows .post start f (xs.take n)
def seq := [H 1 1 1,R 2 1,R 1 9]

example :
    capped 2 3 seq = [old "unfit" 1,old "stale" 0] ∧
    capped 3 3 seq = capped 4 3 seq ∧
    capped 3 3 seq = trial .post 1 3 ∧
    trial .post 1 4 = trial .post 1 3 ∧
    trial .post 2 3 =
      [old "trap" 2,old "stale" 0,old "budget" 0] ∧
    trial .post 2 2 = trial .post 2 3 ∧
    trial .post 2 5 = trial .post 2 4 ∧
    rows .post start 3 [H 1 1 1,R 1 9,R 2 1] =
      [old "unfit" 1,finish,("closed",0,1,9,true)] ∧
    rows .post start 3 [H 1 2 0,R 2 2] =
      [("held",0,2,2,false),("done",3,2,2,true)] ∧
    rows .post start 2 [H 1 2 3,R 1 9] =
      [old "budget" 0,finish] ∧
    rows .post start 3 [H 1 2 1,H 2 2 1,R 3 2] =
      [("held",1,2,2,false),("held",1,3,2,false),
       ("budget",0,3,2,false)] := by decide

def zero : Raw := .add (.litInt 0) (.litInt 0)
def Z : List Instr := [.pushInt 0,.pushInt 0,.add]

example : zero.weight = 3 ∧
    (sessionBootRaw zero).map
      (fun bs => bs.rs.st.ready.map (·.code)) = some [Z] ∧
    (req .post Z (run .post Z {} 9 1).s 1 1 1
      (some (Z,1))).why = "unfit" := by decide

example : start = ⟨some ⟨C.drop 1,[.int 0],1⟩,1,9,false⟩ ∧
    Good C start := by
  constructor
  · decide
  · simp [Good,show start.h =
      some ⟨C.drop 1,[.int 0],1⟩ by decide]
    all_goals decide

#print axioms matrix
#print axioms actual

theorem refused (c s f g b d q) (h : d ≠ c ∨ s.b < b) :
    let o := req .post c s f g b (some (d,q))
    o.s = s ∧ o.u = 0 := by
  unfold req
  dsimp
  grind

theorem billed (c s b q) :
    (run .post c s b q).u =
      (execPartial b [] q c []).used := by
  unfold run
  cases e : execPartial b [] q c [] <;> simp [Partial.used]
  split <;> rfl

example : trial .any 1 4 = trial .any 1 3 ∧
    trial .pre 1 4 = trial .pre 1 2 ∧
    trial .pre 2 4 = trial .pre 2 2 ∧
    rows .post start 4 [H 1 2 4] =
      [("done",3,1,9,true)] ∧
    rows .post start 3 [H 1 2 4] =
      [old "budget" 0] := by decide

#print axioms refused
#print axioms billed
end ReholdAudit

/- Comparison only. A failed retry may lower an experimental comparison
   cap, independently of the slot stamp. Preflight refusals are free.
   Only traps qualify for settlement here. No resume permission is inferred. -/
namespace ReholdCapTrace
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

inductive Why where
  | wide | low | trap (t : Trap) | done | held
  deriving DecidableEq

structure State where
  slot : BoundSlot
  cap : Nat
  asks : Nat
  left : Nat
  deriving DecidableEq

abbrev Request := Nat × Nat

theorem stamp (s : BoundSlot) (b q : Nat) (c : List Instr) :
    boundReholdNarrow b c q s =
    if b ≤ s.bound then
      match boundHold b c q with
      | some h => {s with held := some h, gen := s.gen+1, bound := b}
      | none => s
    else s := by
  unfold boundReholdNarrow boundReholdSingle
  split
  · cases boundHold b c q <;> rfl
  · rfl

-- The alternative b+1 oracle is tested only on the initial push prefix.
def step (oracle attempt settle : Bool) (s : State) (x : Request) : Why × State :=
  let (b,q) := x
  let t := {s with asks := s.asks+1}
  if b > s.cap then (.wide,t)
  else if q > s.left then (.low,t)
  else
    let u := {t with slot := boundReholdNarrow b codeR12 q s.slot,
                     left := s.left-q}
    let failed := {u with cap := if attempt then b else s.cap}
    match execPartial b [] q codeR12 [] with
    | .suspended .. => (.held,{u with cap := b})
    | .done .. => (.done,failed)
    | .trapped e k =>
      let fee := if settle then (if oracle then b+1 else k) else q
      (.trap e,{failed with left := s.left-fee})

def logOf {α β γ : Type} (f : α → β → γ × α) (s : α) :
    List β → List (γ × α)
  | [] => []
  | x::xs => f s x :: logOf f (f s x).2 xs

theorem simulation {α β δ γ : Type} (f : α → β → γ × α)
    (g : δ → β → γ × δ) (R : α → δ → Prop)
    (h : ∀ a d, R a d → ∀ x,
      (f a x).1 = (g d x).1 ∧ R (f a x).2 (g d x).2)
    (xs : List β) (a d) (r : R a d) :
    (logOf f a xs).map Prod.fst = (logOf g d xs).map Prod.fst := by
  induction xs generalizing a d with
  | nil => rfl
  | cons x xs ih =>
    simp only [logOf, List.map, (h a d r x).1,
      ih _ _ (h a d r x).2]

def initial (m : Nat) : State := ⟨slotR8,8,0,m⟩
def run (a p : Bool) (m : Nat) := logOf (step false a p) (initial m)

def checkRow (a p : Bool) (q m : Nat) : Bool :=
  let k := m - (if p then 3 else q)
  let t : State := ⟨slotR8,if a then 2 else 8,1,k⟩
  let v := {t with asks := 2}
  let last : Why × State :=
    if a then (.wide,v)
    else if k < 3 then (.low,v)
    else (.held,⟨{slotR8 with gen := 2, bound := 5},5,2,k-3⟩)
  let xs := [(2,q),(5,3)]
  decide (logOf (step true a p) (initial m) xs = run a p m xs) &&
  decide (run a p m xs = [(.trap .stackOverflow,t),last])

theorem grid : [false,true].all fun a => [false,true].all fun p =>
    [3,4].all fun q => [6,7].all fun m => checkRow a p q m := by decide

-- Both guards fail on the second request. The reason exposes their order.
theorem overlap :
    run true false 6 [(2,4),(5,3)] =
    [(.trap .stackOverflow,⟨slotR8,2,1,2⟩),
     (.wide,⟨slotR8,2,2,2⟩)] := by decide

-- Equal final states hide different execution and rejection histories.
theorem witness :
    let xs := [(2,9),(5,6)]
    let last : State := ⟨slotR8,8,2,0⟩
    run false false 9 xs =
      [(.trap .stackOverflow,⟨slotR8,8,1,0⟩),(.low,last)] ∧
    run false true 9 xs =
      [(.trap .stackOverflow,⟨slotR8,8,1,6⟩),(.trap .stackOverflow,last)] := by
  decide

#print axioms stamp
#print axioms simulation
#print axioms grid
#print axioms overlap
#print axioms witness
end ReholdCapTrace

/- A suffix fit check alone cannot justify reusing a suspension at a
   smaller cap. Each replay below keeps its own original program. -/
namespace NarrowReplay
open AxiomVM AxiomVM.Kernel AxiomProofs.CompileDepthTail

def high : List Instr :=
  [.pushInt 1, .pushInt 1, .pushInt 1, .add, .add, .pushInt 1, .add]
def low : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]
def held : BoundHeld := ⟨[.pushInt 1, .add], [.int 3], 5⟩
def old : BoundSlot := ⟨some held, 1, 3, 0, 0⟩

theorem sameSuspension :
    boundHold 3 high 5 = some held ∧ boundHold 3 low 5 = some held ∧
    held.stack.length = 1 ∧ peakDepth held.code = 1 ∧
    ReholdAudit.fit held 2 = true ∧
    execPartial 2 [] 2 held.code held.stack = .done [.int 4] 2 :=
  ⟨rfl, rfl, rfl, by decide, by decide, rfl⟩

theorem replaySeparates :
    peakDepth (high.take 5) = 3 ∧ peakDepth (low.take 5) = 2 ∧
    execPartial 2 [] 5 high [] = .trapped .stackOverflow 3 ∧
    boundHold 2 high 5 = none ∧ boundHold 2 low 5 = some held ∧
    boundReholdNarrow 2 high 5 old = old ∧
    boundReholdNarrow 2 low 5 old = { old with gen := 2, bound := 2 } :=
  ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

-- Even the entire BoundHeld (including used) is identical.
theorem noHeldOnlyDecision (accept : BoundHeld → Bool)
    (exactAtTwo : ∀ c, boundHold 3 c 5 = some held →
      accept held = (boundHold 2 c 5).isSome) : False := by
  have h := (exactAtTwo high sameSuspension.1).symm.trans
    (exactAtTwo low sameSuspension.2.1)
  rw [replaySeparates.2.2.2.1, replaySeparates.2.2.2.2.1] at h
  contradiction

#print axioms sameSuspension
#print axioms replaySeparates
#print axioms noHeldOnlyDecision
end NarrowReplay
