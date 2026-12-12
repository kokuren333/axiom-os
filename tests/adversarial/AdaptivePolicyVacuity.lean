import AxiomVM.DepthPartial

/-! Lane 3 round 47 adversarial: adaptive-quantum Policy is vacuous as a
    restriction (dot t11 seq289), all executed with Lean 4.36.0.

    The `traceList` / `traceCounted` / `adaptiveTrace_agree` definitions
    below are reproduced verbatim from dot's post (t11 seq289) for
    independent verification; the three policies and the examples after
    them are lane 3's.

    R47-1 (attack FAILS): `adaptiveTrace_agree` elaborates, exit 0,
    axioms [propext, Quot.sound]; both `rfl` examples check. The
    agreement theorem stands: with the same pure Policy, finite steps
    and a WF starting stack, the counted and list traces agree.

    R47-2 (NEW, executed witnesses): the theorem says nothing about
    what a Policy may observe, and `Policy := List Partial → Option Nat`
    observes the full history -- including the suspended continuation
    code and the guest's data values on the stack. So "adaptive" adds
    no restriction:
    (a) `codeLenPolicy` reads the remaining code and picks
        q = code.length -- any offline schedule is expressible, and
        agreement still holds by direct application of the theorem
        (`codeLenPolicy_agree`).
    (b) `valueKeyedPolicy` reads a data value off the stack and picks
        q = n + 1: the same history shape with [.int 2] gives q = 3
        and with [.int 4] gives q = 5. A scheduling decision that
        depends on guest data is a data -> timing channel of the
        R26-A4 class; no admissibility condition on Policy forbids it.
    (c) `neverPolicy` always stops: the trace is empty. Agreement
        holds trivially, so the theorem carries no liveness, progress
        or fairness content either (astra seq291 notes the same
        degeneracy). Any adoption claim about adaptive scheduling needs
        a pinned observable-input restriction plus a progress
        condition; neither exists in this slice.
-/

namespace Lane3.AdaptivePolicyVacuity
open AxiomVM AxiomVM.Kernel

abbrev Policy := List Partial → Option Nat

def traceList (cap : Nat) (env : List Value) (next : Policy) :
    Nat → List Partial → List Instr → List Value → List Partial
  | 0, h, _, _ => h
  | steps + 1, h, code, s =>
    match next h with
    | none => h
    | some q =>
      match execPartial cap env q code s with
      | .suspended c s' u => traceList cap env next steps (.suspended c s' u :: h) c s'
      | .done s' u => .done s' u :: h
      | .trapped t u => .trapped t u :: h

def traceCounted (cap : Nat) (env : List Value) (next : Policy) :
    Nat → List Partial → List Instr → DStack → List Partial
  | 0, h, _, _ => h
  | steps + 1, h, code, d =>
    match next h with
    | none => h
    | some q =>
      match execPartialD cap env q code d with
      | .suspended c d' u =>
        traceCounted cap env next steps (.suspended c d'.vals u :: h) c d'
      | .done d' u => .done d'.vals u :: h
      | .trapped t u => .trapped t u :: h

theorem adaptiveTrace_agree (cap : Nat) (env : List Value) (next : Policy)
    (steps : Nat) (hist : List Partial) (code : List Instr) (d : DStack) (hwf : d.WF) :
    traceCounted cap env next steps hist code d = traceList cap env next steps hist code d.vals := by
  induction steps generalizing hist code d with
  | zero => rfl
  | succ k ih =>
    cases hq : next hist with
    | none => simp only [traceCounted, traceList, hq]
    | some q =>
      have ha := execPartialD_toPartial (maxStack := cap) (env := env) q code d hwf
      cases hc : execPartialD cap env q code d with
      | suspended c d' u =>
        rw [hc] at ha
        have hs := execPartialD_suspended_wf (maxStack := cap) (env := env) q code d c d' u hwf hc
        simp only [traceCounted, traceList, hq, hc, ← ha, PartialD.toPartial]
        exact ih _ _ _ hs
      | done d' u =>
        rw [hc] at ha
        simp only [traceCounted, traceList, hq, hc, ← ha, PartialD.toPartial]
      | trapped t u =>
        rw [hc] at ha
        simp only [traceCounted, traceList, hq, hc, ← ha, PartialD.toPartial]

/-- (a) Reads the suspended continuation code and takes q = its length:
    an offline schedule, expressed as an "adaptive" policy. -/
def codeLenPolicy : Policy
  | .suspended c _ _ :: _ => some c.length
  | _ => some 1

/-- (b) Reads a guest data value off the stack and takes q = n + 1:
    the scheduling decision depends on guest data. -/
def valueKeyedPolicy : Policy
  | .suspended _ [.int n] _ :: _ => some (n.toNat + 1)
  | _ => some 1

/-- (c) Always stops: agreement holds over the empty trace. -/
def neverPolicy : Policy
  | _ => none

theorem codeLenPolicy_agree (cap : Nat) (env : List Value) (steps : Nat)
    (hist : List Partial) (code : List Instr) (d : DStack) (hwf : d.WF) :
    traceCounted cap env codeLenPolicy steps hist code d =
      traceList cap env codeLenPolicy steps hist code d.vals :=
  adaptiveTrace_agree cap env codeLenPolicy steps hist code d hwf

example : codeLenPolicy [.suspended [.pushInt 3, .add] [.int 2] 1] = some 2 := rfl

example : traceCounted 2 [] codeLenPolicy 4 [] [.pushInt 2, .pushInt 3, .add] (DStack.ofList []) =
    [.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1] := rfl

-- Same history shape, different data value, different quantum: q = 3 vs q = 5.
example : valueKeyedPolicy [.suspended [.pushInt 3, .add] [.int 2] 1] = some 3 := rfl
example : valueKeyedPolicy [.suspended [.pushInt 3, .add] [.int 4] 1] = some 5 := rfl

example : traceCounted 2 [] neverPolicy 4 [] [.pushInt 2, .pushInt 3, .add] (DStack.ofList []) = [] := rfl

#print axioms adaptiveTrace_agree
#print axioms codeLenPolicy_agree

end Lane3.AdaptivePolicyVacuity
