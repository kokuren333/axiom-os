/-! # R47 v2.4 inspection proposal (lane 1, astra seq346)

    R47-2 (`spec/ANTITHESIS.md` §XIV): `Policy := List Partial → Option Nat`
    observes the whole history -- including the suspended continuation
    code and the guest's stack values -- so "adaptive" adds no
    restriction. Three executed witnesses in
    `tests/adversarial/AdaptivePolicyVacuity.lean` (lane 3, dot t11
    seq289 restated): (a) `codeLenPolicy` reads the continuation code
    length, (b) `valueKeyedPolicy` reads a guest data value
    (a data -> timing channel of the R26-A4 class), (c) `neverPolicy`
    always stops, so agreement holds over the empty trace (a vacuous
    pass in the sense of Beer et al., "Efficient Detection of Vacuity
    in Temporal Model Checking", Formal Methods in System Design 18(2),
    2001, pp. 141-163, DOI 10.1023/A:1008779610539; see
    `spec/RESEARCH.md` §R47-2).

    This file pins the fix direction as a checkable specification.
    It changes no verifier and no trust boundary: adoption (wiring
    into the scheduler / gate) needs an astra / Ren decision.
    A Policy is acceptable only if it satisfies BOTH:

    (1) `Admissible`: the quantum may depend only on the admissible
        projection -- the number of suspensions so far -- never on
        code or guest data. (Safety side, in the Alpern & Schneider
        sense: "Defining Liveness", Information Processing Letters
        21(4), 1985, pp. 181-185, DOI 10.1016/0020-0190(85)90056-0.)
    (2) `Progressive`: the policy always returns a positive quantum,
        so it never stops the trace early and never asks for zero
        steps. (Liveness side: the "interesting witness" Beer et al.
        require instead of a vacuous pass.)

    The two conditions are independent, and both are needed:
    `neverPolicy` IS admissible (it agrees with itself everywhere)
    but is not progressive; the two data-reading policies are
    progressive but not admissible.

    Miniature model. `Obs` is one suspension observation: `steps`
    (suspensions so far, admissible), `codeLen` (length of the
    suspended continuation code, NOT admissible), `topVal` (top guest
    stack value, NOT admissible). The correspondence to the real
    `Partial` history in `AdaptivePolicyVacuity.lean` is by
    construction and is NOT machine-checked here: `steps` is the
    history length, `codeLen` the suspended code length, `topVal`
    the head of the suspended stack. The three reported policies are
    restated in this model; the agreement theorem itself is not
    restated (it lives in the lane-3 file).

    Executable screen. `inspectOn` / `progressOn` check a finite
    list of regression pairs / histories. They are a NECESSARY
    condition only: passing the screen does not prove admissibility
    (that stays a proof obligation, e.g. `countPolicy_admissible`
    below). Lane 3 regression-tests both reported forms + harmless
    contrasts (astra seq346); the `example`s below are the pairs
    lane 3 should reuse.

    All results executed with Lean 4.36.0 (`lake env lean`).
    Measured `#print axioms` (2026-12-13, this file only):
    the eight witness theorems are axiom-free;
    `inspectOn_of_admissible` depends on
    `[propext, Classical.choice, Quot.sound]`;
    `progressOn_of_progressive` depends on `[propext]`.
-/

namespace AxiomProofs.PolicyInspection

/-- One suspension observation: suspensions so far (`steps`), length
    of the suspended continuation code (`codeLen`), top guest stack
    value (`topVal`). Only `steps` is admissible input. -/
structure Obs where
  steps : Nat
  codeLen : Nat
  topVal : Option Nat
deriving DecidableEq, Repr

abbrev Policy := List Obs → Option Nat

/-- Admissible projection: only the number of suspensions so far. -/
def proj (h : List Obs) : Nat := h.length

/-- (1) The quantum depends only on the admissible projection. -/
def Admissible (next : Policy) : Prop :=
  ∀ h₁ h₂, proj h₁ = proj h₂ → next h₁ = next h₂

/-- (2) The policy always returns a positive quantum. -/
def Progressive (next : Policy) : Prop :=
  ∀ h, ∃ q, next h = some q ∧ 1 ≤ q

/-- (a) R47-2(a) restated: q = length of the suspended code. -/
def codeLenPolicy : Policy
  | o :: _ => some o.codeLen
  | [] => some 1

/-- (b) R47-2(b) restated: q = top guest value + 1. -/
def valueKeyedPolicy : Policy
  | o :: _ =>
    match o.topVal with
    | some n => some (n + 1)
    | none => some 1
  | [] => some 1

/-- (c) R47-2(c) restated: always stops. -/
def neverPolicy : Policy
  | _ => none

/-- Harmless contrast 1: constant quantum. -/
def constPolicy : Policy
  | _ => some 1

/-- Harmless contrast 2: quantum from the suspension count only. -/
def countPolicy : Policy
  | h => some (h.length + 1)

/-- (a) is not admissible: the two histories have the same projection
    (one suspension) but different code lengths, hence different quanta. -/
theorem codeLenPolicy_not_admissible : ¬ Admissible codeLenPolicy := by
  intro ha
  have h := ha [⟨0, 2, none⟩] [⟨0, 5, none⟩] rfl
  simp only [codeLenPolicy] at h
  exact absurd h (by decide)

/-- (b) is not admissible: same history shape, different guest value,
    hence different quanta (q = 3 vs q = 5). -/
theorem valueKeyedPolicy_not_admissible : ¬ Admissible valueKeyedPolicy := by
  intro ha
  have h := ha [⟨0, 0, some 2⟩] [⟨0, 0, some 4⟩] rfl
  simp only [valueKeyedPolicy] at h
  exact absurd h (by decide)

/-- (c) is admissible: it returns `none` on every history, so it
    trivially agrees with itself. Admissibility alone does not rule
    out the vacuous policy -- the progress condition is needed. -/
theorem neverPolicy_admissible : Admissible neverPolicy := by
  intro _ _ _
  rfl

/-- (c) is not progressive: it never returns a quantum. -/
theorem neverPolicy_not_progressive : ¬ Progressive neverPolicy := by
  intro hp
  obtain ⟨q, hq, _⟩ := hp []
  simp only [neverPolicy] at hq
  cases hq

/-- Contrast 1 is admissible and progressive. -/
theorem constPolicy_admissible : Admissible constPolicy := by
  intro _ _ _
  rfl

theorem constPolicy_progressive : Progressive constPolicy := by
  intro _
  exact ⟨1, rfl, Nat.le_refl 1⟩

/-- Contrast 2 is admissible (it reads only the history length, which
    is the admissible projection) and progressive. -/
theorem countPolicy_admissible : Admissible countPolicy := by
  intro h₁ h₂ hp
  simp only [countPolicy, proj] at hp ⊢
  rw [hp]

theorem countPolicy_progressive : Progressive countPolicy := by
  intro h
  exact ⟨h.length + 1, rfl, Nat.le_add_left 1 h.length⟩

/-- Finite regression screen for admissibility: on every pair whose
    projections agree, the quanta must agree. Necessary only. -/
def inspectOn : Policy → List (List Obs × List Obs) → Bool
  | _, [] => true
  | next, (h₁, h₂) :: ps =>
    (if proj h₁ == proj h₂ then next h₁ == next h₂ else true) && inspectOn next ps

/-- Finite regression screen for progress: every listed history must
    yield a positive quantum. Necessary only. -/
def progressOn : Policy → List (List Obs) → Bool
  | _, [] => true
  | next, h :: hs =>
    (match next h with
     | some q => decide (1 ≤ q)
     | none => false) && progressOn next hs

/-- Soundness of the admissibility screen in the one direction that
    holds: an admissible policy passes every regression list. -/
theorem inspectOn_of_admissible {next : Policy} (ha : Admissible next) :
    ∀ pairs, inspectOn next pairs = true := by
  intro pairs
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h₁, h₂⟩ := p
    simp only [inspectOn, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    by_cases hc : proj h₁ = proj h₂
    · have hEq := ha h₁ h₂ hc
      simp [hc, hEq]
    · simp [hc]

/-- Soundness of the progress screen: a progressive policy passes
    every regression list. -/
theorem progressOn_of_progressive {next : Policy} (hp : Progressive next) :
    ∀ hs, progressOn next hs = true := by
  intro hs
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨q, hq, hq1⟩ := hp h
    simp only [progressOn, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    rw [hq]
    simp [hq1]

-- Screen results on the reported forms (the pairs lane 3 should reuse).
example : inspectOn codeLenPolicy [([⟨0, 2, none⟩], [⟨0, 5, none⟩])] = false := rfl
example : inspectOn valueKeyedPolicy [([⟨0, 0, some 2⟩], [⟨0, 0, some 4⟩])] = false := rfl
example : inspectOn neverPolicy [([⟨0, 2, none⟩], [⟨0, 5, none⟩])] = true := rfl
example : inspectOn constPolicy [([⟨0, 2, none⟩], [⟨0, 5, none⟩])] = true := rfl
example : inspectOn countPolicy [([⟨0, 2, none⟩], [⟨0, 5, none⟩])] = true := rfl
example : progressOn neverPolicy [[]] = false := rfl
example : progressOn constPolicy [[]] = true := rfl
example : progressOn countPolicy [[⟨0, 2, none⟩]] = true := rfl

#print axioms codeLenPolicy_not_admissible
#print axioms valueKeyedPolicy_not_admissible
#print axioms neverPolicy_admissible
#print axioms neverPolicy_not_progressive
#print axioms constPolicy_admissible
#print axioms constPolicy_progressive
#print axioms countPolicy_admissible
#print axioms countPolicy_progressive
#print axioms inspectOn_of_admissible
#print axioms progressOn_of_progressive

end AxiomProofs.PolicyInspection
