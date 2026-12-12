import AxiomVM.Kernel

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
    `Partial` history in `AdaptivePolicyVacuity.lean` is now
    machine-checked in the R56-3 section below (`projectHistory`):
    `steps` is the suspension INDEX (0-based, counting only
    `.suspended` entries -- NOT the history length, which was the
    un-checked claim lane 3 refuted in R56-3), `codeLen` the
    suspended code length, `topVal` the head of the suspended stack
    (`.done` / `.trapped` entries contribute nothing). The three
    reported policies are restated in this model; the agreement
    theorem itself is not restated (it lives in the lane-3 file).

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
    R56-3 (round 69): `projectHistoryAux_length`,
    `projectHistory_length`, `proj_projectHistory`,
    `realCountPolicy_admissible`, `countPolicy_transfer` each depend
    on `[propext]` only.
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

/-! ## R56-3 correspondence (lane 1, round 69)

    Lane 3 (`tests/adversarial/PolicyCorrespondenceAttack.lean`)
    showed the miniature `Obs` model did not cover the real `Partial`
    history: `proj h = h.length` counts every outcome, not
    suspensions, and `codeLen` / `topVal` are undefined on `.done` /
    `.trapped` entries. This section closes that gap as a
    machine-checked projection: `projectHistory` maps a real history
    to the miniature observation list, keeping only `.suspended`
    entries, with `steps` = the suspension index (0-based),
    `codeLen` = the suspended code length, and `topVal` = the head
    guest value (`.nat n` → `n`, `.int n` → `n.toNat`, `.bool` →
    absent). `.done` / `.trapped` entries contribute nothing, and
    the projected length IS the suspension count
    (`projectHistory_length`, `proj_projectHistory`). The miniature
    `countPolicy` transfers to the real history as `realCountPolicy`
    (`countPolicy_transfer`).

    Scope correction (round 69 addendum, per lane 3 R58-2,
    commit `816589d`, `PolicyCorrespondenceCompare.lean`): this
    section proves the PROJECTION correspondence lemma only. It
    does NOT close R56-3 as a whole. A kind- or order-dependent
    real policy is invisible to the projection exactly as it was
    invisible to `h.length`: two histories with the same extracted
    suspended subsequence and the same suspension count are
    distinguished by a policy reading whether anything completed
    (q 1 vs 5) and by a policy reading whether the suspension came
    first (q 5 vs 1), while `projectHistory` maps both pairs to
    the same observation list. Full closure needs candidate (ii):
    an outcome-kind column in `Obs`, a restated `Admissible`, and
    a re-proved screen -- a redesign of the miniature, not a
    counting fix. What is NOT closed here: whether the real
    scheduler feeds the policy exactly this history (per
    `AdaptivePolicyVacuity.lean` it does), and wiring the screen
    into the scheduler / gate still needs an astra / Ren decision.
    Limitation: `.int` negatives truncate via `Int.toNat` (`-1`
    and `0` both project to `some 0`); the miniature model cannot
    distinguish them, so a policy keyed on the sign of an `.int`
    top value is outside the projected model.
-/

open AxiomVM AxiomVM.Kernel

/-- Number of suspensions in a real history. `.done` / `.trapped` contribute 0. -/
def suspCount : List Partial → Nat
  | [] => 0
  | .suspended _ _ _ :: ps => suspCount ps + 1
  | _ :: ps => suspCount ps

/-- Guest value projected to a natural: `.bool` has no numeric reading. -/
def valToNat : Value → Option Nat
  | .nat n => some n
  | .int n => some n.toNat
  | .bool _ => none

/-- Project a real history to miniature observations, keeping only
    `.suspended` entries; `i` is the suspension index so far. -/
def projectHistoryAux : Nat → List Partial → List Obs
  | _, [] => []
  | i, .suspended code stack _ :: ps =>
    { steps := i, codeLen := code.length, topVal := stack.head?.bind valToNat } ::
      projectHistoryAux (i + 1) ps
  | i, _ :: ps => projectHistoryAux i ps

/-- The miniature observation list of a real history. -/
def projectHistory (h : List Partial) : List Obs := projectHistoryAux 0 h

theorem projectHistoryAux_length (i : Nat) (h : List Partial) :
    (projectHistoryAux i h).length = suspCount h := by
  induction h generalizing i with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | done s u => simp [projectHistoryAux, suspCount, ih]
    | suspended c s u => simp [projectHistoryAux, suspCount, ih]
    | trapped t u => simp [projectHistoryAux, suspCount, ih]

theorem projectHistory_length (h : List Partial) :
    (projectHistory h).length = suspCount h :=
  projectHistoryAux_length 0 h

theorem proj_projectHistory (h : List Partial) :
    proj (projectHistory h) = suspCount h :=
  projectHistory_length h

/-- `.done` and `.trapped` entries are invisible to the projection. -/
theorem projectHistory_done_cons (s : List Value) (u : Nat) (h : List Partial) :
    projectHistory (.done s u :: h) = projectHistory h := rfl

theorem projectHistory_trapped_cons (t : Trap) (u : Nat) (h : List Partial) :
    projectHistory (.trapped t u :: h) = projectHistory h := rfl

/-- R56-3 witness (1): two length-1 real histories have suspension counts 0 and 1. -/
example : suspCount [.done [.int 5] 2] = 0 := rfl
example : suspCount [.suspended [.pushInt 3, .add] [.int 2] 1] = 1 := rfl

/-- R56-3 witness (2): the real trace of length 2 holds exactly 1 suspension. -/
example : suspCount [.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1] = 1 := rfl
example : ([.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1] : List Partial).length = 2 := rfl

/-- R56-3 witness (3): a real policy branching on the outcome kind gives
    different quanta on two histories of the same length -- a dependence
    the miniature `Obs` (no kind field) cannot express. The projection
    erases it: the `.done` history projects to `[]`, the `.suspended`
    one to a single observation. -/
def kindPolicy : List Partial → Option Nat
  | .done _ _ :: _ => some 2
  | .suspended _ _ _ :: _ => some 5
  | _ => some 1

example : kindPolicy [.done [.int 5] 2] = some 2 := rfl
example : kindPolicy [.suspended [.pushInt 3, .add] [.int 2] 1] = some 5 := rfl
example : projectHistory [.done [.int 5] 2] = [] := rfl
example : projectHistory [.suspended [.pushInt 3, .add] [.int 2] 1] =
    [{ steps := 0, codeLen := 2, topVal := some 2 }] := rfl

/-- The honest real-history analogue of miniature `countPolicy`: it reads
    only the suspension count. -/
def realCountPolicy : List Partial → Option Nat
  | h => some (suspCount h + 1)

/-- `realCountPolicy` depends only on the suspension count. -/
theorem realCountPolicy_admissible (h₁ h₂ : List Partial) :
    suspCount h₁ = suspCount h₂ → realCountPolicy h₁ = realCountPolicy h₂ := by
  intro hEq
  simp only [realCountPolicy, hEq]

/-- The transfer: the real policy is the miniature policy of the projection. -/
theorem countPolicy_transfer (h : List Partial) :
    realCountPolicy h = countPolicy (projectHistory h) := by
  simp only [realCountPolicy, countPolicy, projectHistory_length]

#print axioms projectHistoryAux_length
#print axioms projectHistory_length
#print axioms proj_projectHistory
#print axioms realCountPolicy_admissible
#print axioms countPolicy_transfer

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
