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

/-! ## R56-3 candidate (ii): outcome-kind column (lane 1, round 71)

    Lane 3 R58-2 (`tests/adversarial/PolicyCorrespondenceCompare.lean`,
    commit `816589d`) showed the candidate-(i) projection above cannot
    close R56-3: two histories with the same extracted suspended
    subsequence and the same suspension count are distinguished by a
    real policy reading whether anything completed (q 1 vs 5) and by
    one reading whether the suspension came first (q 5 vs 1). The
    miniature `Obs` has no kind field, so those policies are
    inexpressible in it -- the screen cannot even see them.

    This section implements candidate (ii) as a REDESIGN of the
    miniature, in this file only: every outcome entry projects to one
    `ObsK` observation carrying its outcome kind (`OutcomeKind`),
    and the admissible projection becomes the pair
    (suspension count, kind sequence). A policy may therefore depend
    on the kind sequence -- e.g. the R58-2 kind reader below IS
    admissible in the new model -- but still never on `codeLen` /
    `topVal` (code or guest data). The old model is kept untouched
    above; `ObsK` is a separate miniature, and both projections from
    the real history are machine-checked here. The contrast is
    pinned as an executed example: the two R58-2 histories project
    to the SAME old observation list but to DIFFERENT kind sequences,
    so the new screen sees what the old one conflated.

    No verifier and no trust-boundary change. Adoption (replacing
    the old miniature in the R47 v2.4 proposal, wiring the new
    screen into the scheduler / gate) still needs an astra / Ren
    decision. All results executed with Lean 4.36.0
    (`lake env lean`); `#print axioms` for the new theorems is at
    the end of this section.
-/

/-- Outcome kind of one entry in a real history. -/
inductive OutcomeKind where
  | done | suspended | trapped
deriving DecidableEq, Repr

/-- Kind of a real history entry. -/
def partialKind : Partial → OutcomeKind
  | .done _ _ => .done
  | .suspended _ _ _ => .suspended
  | .trapped _ _ => .trapped

/-- One observation in the kind-carrying miniature: position index
    (`steps`), outcome kind (`kind`), suspended code length
    (`codeLen`, 0 unless suspended), top guest value (`topVal`).
    `steps` is the position in the full outcome list; it is a
    function of the projection (same kind sequence ⇒ same length ⇒
    same positions), so reading it alone is admissible. -/
structure ObsK where
  steps : Nat
  kind : OutcomeKind
  codeLen : Nat
  topVal : Option Nat
deriving DecidableEq, Repr

abbrev PolicyK := List ObsK → Option Nat

/-- Number of suspensions in a kind-carrying observation list. -/
def suspCountK : List ObsK → Nat
  | [] => 0
  | o :: os => (if o.kind = .suspended then 1 else 0) + suspCountK os

/-- (ii) Admissible projection: suspension count + kind sequence. -/
def projK (h : List ObsK) : Nat × List OutcomeKind :=
  (suspCountK h, h.map ObsK.kind)

/-- (ii-1) The quantum depends only on the admissible projection. -/
def AdmissibleK (next : PolicyK) : Prop :=
  ∀ h₁ h₂, projK h₁ = projK h₂ → next h₁ = next h₂

/-- (ii-2) The policy always returns a positive quantum. -/
def ProgressiveK (next : PolicyK) : Prop :=
  ∀ h, ∃ q, next h = some q ∧ 1 ≤ q

/-- (a) R47-2(a) restated in the kind model: q = suspended code length. -/
def codeLenPolicyK : PolicyK
  | o :: _ => some o.codeLen
  | [] => some 1

/-- (b) R47-2(b) restated in the kind model: q = top guest value + 1. -/
def valueKeyedPolicyK : PolicyK
  | o :: _ =>
    match o.topVal with
    | some n => some (n + 1)
    | none => some 1
  | [] => some 1

/-- (c) R47-2(c) restated in the kind model: always stops. -/
def neverPolicyK : PolicyK
  | _ => none

/-- Harmless contrast 1: constant quantum. -/
def constPolicyK : PolicyK
  | _ => some 1

/-- Harmless contrast 2: quantum from the suspension count only. -/
def countPolicyK : PolicyK
  | h => some (suspCountK h + 1)

/-- R58-2 kind reader: quantum from the FIRST outcome kind
    (completed → 2, suspended → 5, trapped → 1). -/
def kindPolicyK : PolicyK
  | o :: _ =>
    match o.kind with
    | .done => some 2
    | .suspended => some 5
    | .trapped => some 1
  | [] => some 1

/-- (a) is not admissible in the kind model either: same projection
    (one suspension, kind sequence `[.suspended]`) but q = 2 vs 5. -/
theorem codeLenPolicyK_not_admissible : ¬ AdmissibleK codeLenPolicyK := by
  intro ha
  have h := ha [⟨0, .suspended, 2, none⟩] [⟨0, .suspended, 5, none⟩] rfl
  simp only [codeLenPolicyK] at h
  exact absurd h (by decide)

/-- (b) is not admissible in the kind model either: same projection,
    different guest value, hence q = 3 vs 5. -/
theorem valueKeyedPolicyK_not_admissible : ¬ AdmissibleK valueKeyedPolicyK := by
  intro ha
  have h := ha [⟨0, .suspended, 0, some 2⟩] [⟨0, .suspended, 0, some 4⟩] rfl
  simp only [valueKeyedPolicyK] at h
  exact absurd h (by decide)

/-- (c) is admissible: it returns `none` everywhere. -/
theorem neverPolicyK_admissible : AdmissibleK neverPolicyK := by
  intro _ _ _
  rfl

/-- (c) is not progressive: it never returns a quantum. -/
theorem neverPolicyK_not_progressive : ¬ ProgressiveK neverPolicyK := by
  intro hp
  obtain ⟨q, hq, _⟩ := hp []
  simp only [neverPolicyK] at hq
  cases hq

/-- Contrast 1 is admissible and progressive. -/
theorem constPolicyK_admissible : AdmissibleK constPolicyK := by
  intro _ _ _
  rfl

theorem constPolicyK_progressive : ProgressiveK constPolicyK := by
  intro _
  exact ⟨1, rfl, Nat.le_refl 1⟩

/-- Contrast 2 is admissible (it reads only the suspension count,
    the first component of the projection) and progressive. -/
theorem countPolicyK_admissible : AdmissibleK countPolicyK := by
  intro h₁ h₂ hp
  have hfst : suspCountK h₁ = suspCountK h₂ := congrArg Prod.fst hp
  simp only [countPolicyK, hfst]

theorem countPolicyK_progressive : ProgressiveK countPolicyK := by
  intro h
  exact ⟨suspCountK h + 1, rfl, Nat.le_add_left 1 (suspCountK h)⟩

/-- The R58-2 kind reader IS admissible in the kind model: it reads
    only the first outcome kind, which the kind sequence determines.
    This is the point of candidate (ii) -- kind dependence is now
    expressible, so the screen can see it instead of conflating it. -/
theorem kindPolicyK_admissible : AdmissibleK kindPolicyK := by
  intro h₁ h₂ hp
  have hk : h₁.map ObsK.kind = h₂.map ObsK.kind := congrArg Prod.snd hp
  cases h₁ with
  | nil =>
    cases h₂ with
    | nil => rfl
    | cons o₂ os₂ => simp at hk
  | cons o₁ os₁ =>
    cases h₂ with
    | nil => simp at hk
    | cons o₂ os₂ =>
      have hkind : o₁.kind = o₂.kind := by
        injection hk with hkind _
      simp only [kindPolicyK, hkind]

/-- The kind reader is progressive: it always returns a positive quantum. -/
theorem kindPolicyK_progressive : ProgressiveK kindPolicyK := by
  intro h
  cases h with
  | nil => exact ⟨1, rfl, Nat.le_refl 1⟩
  | cons o os =>
    cases hk : o.kind with
    | done => exact ⟨2, by simp [kindPolicyK, hk], by decide⟩
    | suspended => exact ⟨5, by simp [kindPolicyK, hk], by decide⟩
    | trapped => exact ⟨1, by simp [kindPolicyK, hk], Nat.le_refl 1⟩

/-- Finite regression screen for admissibility in the kind model.
    Necessary only, as before. -/
def inspectOnK : PolicyK → List (List ObsK × List ObsK) → Bool
  | _, [] => true
  | next, (h₁, h₂) :: ps =>
    (if projK h₁ = projK h₂ then next h₁ == next h₂ else true) && inspectOnK next ps

/-- Finite regression screen for progress in the kind model.
    Necessary only, as before. -/
def progressOnK : PolicyK → List (List ObsK) → Bool
  | _, [] => true
  | next, h :: hs =>
    (match next h with
     | some q => decide (1 ≤ q)
     | none => false) && progressOnK next hs

/-- Soundness of the kind-model admissibility screen: an admissible
    policy passes every regression list. -/
theorem inspectOnK_of_admissibleK {next : PolicyK} (ha : AdmissibleK next) :
    ∀ pairs, inspectOnK next pairs = true := by
  intro pairs
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h₁, h₂⟩ := p
    simp only [inspectOnK, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    by_cases hc : projK h₁ = projK h₂
    · have hEq := ha h₁ h₂ hc
      simp [hc, hEq]
    · simp [hc]

/-- Soundness of the kind-model progress screen: a progressive policy
    passes every regression list. -/
theorem progressOnK_of_progressiveK {next : PolicyK} (hp : ProgressiveK next) :
    ∀ hs, progressOnK next hs = true := by
  intro hs
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨q, hq, hq1⟩ := hp h
    simp only [progressOnK, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    rw [hq]
    simp [hq1]

-- Screen results in the kind model (the pairs lane 3 should reuse).
example : inspectOnK codeLenPolicyK [([⟨0, .suspended, 2, none⟩], [⟨0, .suspended, 5, none⟩])] = false := rfl
example : inspectOnK valueKeyedPolicyK [([⟨0, .suspended, 0, some 2⟩], [⟨0, .suspended, 0, some 4⟩])] = false := rfl
example : inspectOnK neverPolicyK [([⟨0, .suspended, 2, none⟩], [⟨0, .suspended, 5, none⟩])] = true := rfl
example : inspectOnK constPolicyK [([⟨0, .suspended, 2, none⟩], [⟨0, .suspended, 5, none⟩])] = true := rfl
example : inspectOnK countPolicyK [([⟨0, .suspended, 2, none⟩], [⟨0, .suspended, 5, none⟩])] = true := rfl
-- The kind reader passes on a kind-differing pair: the projections
-- differ, so the pair is skipped -- the screen sees the distinction.
example : inspectOnK kindPolicyK [([⟨0, .done, 0, none⟩], [⟨0, .suspended, 0, none⟩])] = true := rfl
example : inspectOnK kindPolicyK [([⟨0, .done, 0, none⟩], [⟨0, .done, 0, none⟩])] = true := rfl
example : progressOnK neverPolicyK [[]] = false := rfl
example : progressOnK constPolicyK [[]] = true := rfl
example : progressOnK kindPolicyK [[⟨0, .done, 0, none⟩]] = true := rfl

/-- Project a real history to kind-carrying observations, keeping
    EVERY entry; `i` is the position index in the full outcome list. -/
def projectHistoryKAux : Nat → List Partial → List ObsK
  | _, [] => []
  | i, .done s _u :: ps =>
    { steps := i, kind := .done, codeLen := 0, topVal := s.head?.bind valToNat } ::
      projectHistoryKAux (i + 1) ps
  | i, .suspended code stack _ :: ps =>
    { steps := i, kind := .suspended, codeLen := code.length, topVal := stack.head?.bind valToNat } ::
      projectHistoryKAux (i + 1) ps
  | i, .trapped _ _ :: ps =>
    { steps := i, kind := .trapped, codeLen := 0, topVal := none } ::
      projectHistoryKAux (i + 1) ps

/-- The kind-carrying observation list of a real history. -/
def projectHistoryK (h : List Partial) : List ObsK := projectHistoryKAux 0 h

theorem projectHistoryK_length (h : List Partial) :
    (projectHistoryK h).length = h.length := by
  have gen : ∀ (i : Nat) (h : List Partial), (projectHistoryKAux i h).length = h.length := by
    intro i h
    induction h generalizing i with
    | nil => simp [projectHistoryKAux]
    | cons p ps ih =>
      cases p with
      | done s u => simp [projectHistoryKAux, ih]
      | suspended c s u => simp [projectHistoryKAux, ih]
      | trapped t u => simp [projectHistoryKAux, ih]
  exact gen 0 h

theorem kindSeq_projectHistoryK (h : List Partial) :
    (projectHistoryK h).map ObsK.kind = h.map partialKind := by
  have gen : ∀ (i : Nat) (h : List Partial),
      (projectHistoryKAux i h).map ObsK.kind = h.map partialKind := by
    intro i h
    induction h generalizing i with
    | nil => simp [projectHistoryKAux]
    | cons p ps ih =>
      cases p with
      | done s u => simp [projectHistoryKAux, partialKind, ih]
      | suspended c s u => simp [projectHistoryKAux, partialKind, ih]
      | trapped t u => simp [projectHistoryKAux, partialKind, ih]
  exact gen 0 h

theorem suspCountK_projectHistoryK (h : List Partial) :
    suspCountK (projectHistoryK h) = suspCount h := by
  have gen : ∀ (i : Nat) (h : List Partial), suspCountK (projectHistoryKAux i h) = suspCount h := by
    intro i h
    induction h generalizing i with
    | nil => simp [projectHistoryKAux, suspCountK, suspCount]
    | cons p ps ih =>
      cases p with
      | done s u => simp [projectHistoryKAux, suspCountK, suspCount, ih]
      | suspended c s u =>
        simp [projectHistoryKAux, suspCountK, suspCount, ih] <;> omega
      | trapped t u => simp [projectHistoryKAux, suspCountK, suspCount, ih]
  exact gen 0 h

/-- The kind-model projection of a real history is exactly
    (suspension count, kind sequence). -/
theorem projK_projectHistoryK (h : List Partial) :
    projK (projectHistoryK h) = (suspCount h, h.map partialKind) := by
  simp only [projK, suspCountK_projectHistoryK, kindSeq_projectHistoryK]

/-- R58-2 witnesses restated in the kind model: the two histories
    have the same suspension count (1) but different kind sequences,
    and the kind reader gives q = 2 vs q = 5 -- the distinction the
    old projection erased. -/
example : kindPolicyK (projectHistoryK [.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1]) = some 2 := rfl
example : kindPolicyK (projectHistoryK [.suspended [.pushInt 3, .add] [.int 2] 1, .done [.int 5] 2]) = some 5 := rfl
example : projK (projectHistoryK [.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1]) ≠
    projK (projectHistoryK [.suspended [.pushInt 3, .add] [.int 2] 1, .done [.int 5] 2]) := by decide

/-- R59-2 terminal histories ARE distinguished in the kind model:
    a completed history and a trapped history project to different
    kind sequences (the old model mapped both to `[]`), and the kind
    reader gives different quanta on them. -/
example : projectHistoryK [.done [.int 5] 2] =
    [{ steps := 0, kind := .done, codeLen := 0, topVal := some 5 }] := rfl
example : projectHistoryK [.trapped .stackOverflow 0] =
    [{ steps := 0, kind := .trapped, codeLen := 0, topVal := none }] := rfl
example : projK (projectHistoryK [.done [.int 5] 2]) ≠
    projK (projectHistoryK [.trapped .stackOverflow 0]) := by decide
example : kindPolicyK (projectHistoryK [.done [.int 5] 2]) = some 2 := rfl
example : kindPolicyK (projectHistoryK [.trapped .stackOverflow 0]) = some 1 := rfl

/-- R59-3 is NOT closed by candidate (ii): the kind model keeps the
    same `valToNat` value projection, so the sign collision survives
    -- the two suspended entries project to the identical observation.
    It IS closed by the injective `valToCode` projection below
    (`projectHistoryKV`, round 72): the two entries below project
    to different KV observations. The example is kept as the
    record of the shipped projection's collision. -/
example : projectHistoryK [.suspended [.pushInt 3, .add] [.int (-1)] 1] =
    projectHistoryK [.suspended [.pushInt 3, .add] [.int 0] 1] := rfl

/-- The contrast that motivates candidate (ii): the OLD projection
    maps both R58-2 histories to the SAME single observation, so the
    old screen cannot see the kind distinction at all. -/
example : projectHistory [.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1] =
    projectHistory [.suspended [.pushInt 3, .add] [.int 2] 1, .done [.int 5] 2] := rfl

/-- The miniature `countPolicyK` transfers to the real history as
    `realCountPolicy`, exactly as in the old model. -/
theorem countPolicyK_transfer (h : List Partial) :
    realCountPolicy h = countPolicyK (projectHistoryK h) := by
  simp only [realCountPolicy, countPolicyK, suspCountK_projectHistoryK]

/-- The real kind reader is the miniature kind reader of the
    kind-carrying projection. -/
theorem kindPolicyK_transfer (h : List Partial) :
    kindPolicy h = kindPolicyK (projectHistoryK h) := by
  cases h with
  | nil => rfl
  | cons p ps =>
    cases p with
    | done s u => rfl
    | suspended c s u => rfl
    | trapped t u => rfl

#print axioms codeLenPolicyK_not_admissible
#print axioms valueKeyedPolicyK_not_admissible
#print axioms neverPolicyK_admissible
#print axioms neverPolicyK_not_progressive
#print axioms constPolicyK_admissible
#print axioms constPolicyK_progressive
#print axioms countPolicyK_admissible
#print axioms countPolicyK_progressive
#print axioms kindPolicyK_admissible
#print axioms kindPolicyK_progressive
#print axioms inspectOnK_of_admissibleK
#print axioms progressOnK_of_progressiveK
#print axioms projectHistoryK_length
#print axioms kindSeq_projectHistoryK
#print axioms suspCountK_projectHistoryK
#print axioms projK_projectHistoryK
#print axioms countPolicyK_transfer
#print axioms kindPolicyK_transfer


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

/-! ## R59-3 closure (round 72): an injective value projection

    Lane 3 round 59 (`tests/adversarial/TopValCollisionAttack.lean`)
    executed two collisions of the shipped `valToNat`:
    (A) `.int (-1)` and `.int 0` both project to `some 0`
    (sign truncated by `Int.toNat`); (B) `.bool true`, `.bool
    false` and an empty stack all project to `none`.
    Candidate (ii) kept `valToNat`, so the collisions survived
    in the kind model (example above).

    This section closes R59-3 in a NEW projection that keeps the
    kind column and replaces `valToNat` by an injective code
    `valToCode : Value → Nat` (tag in the low bits, payload
    above). The old `valToNat` / `projectHistory` /
    `projectHistoryK` are kept untouched, so lane 3's attack
    file still compiles against the shipped projection it
    documents; adoption of the new projection (wiring into the
    scheduler / gate) needs an astra / Ren decision, as with
    candidate (ii).
-/

/-- Injective code for `Int`: non-negatives to even numbers,
    negatives to odd numbers. -/
def intCode : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

theorem intCode_injective : Function.Injective intCode := by
  intro a b h
  cases a with
  | ofNat n =>
    cases b with
    | ofNat m =>
      have hnm : n = m := by
        have h' : 2 * n = 2 * m := h
        omega
      rw [hnm]
    | negSucc m =>
      exfalso
      have h' : 2 * n = 2 * m + 1 := h
      omega
  | negSucc n =>
    cases b with
    | ofNat m =>
      exfalso
      have h' : 2 * n + 1 = 2 * m := h
      omega
    | negSucc m =>
      have hnm : n = m := by
        have h' : 2 * n + 1 = 2 * m + 1 := h
        omega
      rw [hnm]

/-- Injective value code: tag in the low bits (`0` = `.nat`,
    `1` = `.int`, `2` = `.bool`), payload above the tag:
    `.nat n ↦ 3n`, `.int n ↦ 3 * intCode n + 1`,
    `.bool b ↦ 3 * b.toNat + 2`. -/
def valToCode : Value → Nat
  | .nat n => 3 * n
  | .int n => 3 * intCode n + 1
  | .bool b => 3 * b.toNat + 2

theorem valToCode_injective : Function.Injective valToCode := by
  intro v w h
  cases v with
  | nat n =>
    cases w with
    | nat m =>
      have hnm : n = m := by simp only [valToCode] at h; omega
      exact congrArg Value.nat hnm
    | int m => exfalso; simp only [valToCode] at h; omega
    | bool b => exfalso; simp only [valToCode] at h; omega
  | int n =>
    cases w with
    | nat m => exfalso; simp only [valToCode] at h; omega
    | int m =>
      have hnm : intCode n = intCode m := by simp only [valToCode] at h; omega
      exact congrArg Value.int (intCode_injective hnm)
    | bool b => exfalso; simp only [valToCode] at h; omega
  | bool b =>
    cases w with
    | nat m => exfalso; simp only [valToCode] at h; omega
    | int m => exfalso; simp only [valToCode] at h; omega
    | bool b' =>
      have hbb : b = b' := by
        have h' : 3 * b.toNat + 2 = 3 * b'.toNat + 2 := h
        cases b <;> cases b' <;> simp_all
      exact congrArg Value.bool hbb

/-- Kind-carrying projection with injective value codes: same
    as `projectHistoryK`, but `topVal` carries `valToCode`
    instead of `valToNat`. -/
def projectHistoryKVAux : Nat → List Partial → List ObsK
  | _, [] => []
  | i, .done s _ :: ps =>
    { steps := i, kind := .done, codeLen := 0, topVal := s.head?.map valToCode } ::
      projectHistoryKVAux (i + 1) ps
  | i, .suspended code stack _ :: ps =>
    { steps := i, kind := .suspended, codeLen := code.length, topVal := stack.head?.map valToCode } ::
      projectHistoryKVAux (i + 1) ps
  | i, .trapped _ _ :: ps =>
    { steps := i, kind := .trapped, codeLen := 0, topVal := none } ::
      projectHistoryKVAux (i + 1) ps

/-- The kind-carrying, value-injective observation list of a
    real history. -/
def projectHistoryKV (h : List Partial) : List ObsK := projectHistoryKVAux 0 h

/-- R59-3 (A) closed in the KV projection: sign is distinguished. -/
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.int (-1)] 1] ≠
    projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0] 1] := by decide

/-- R59-3 (B) closed in the KV projection: bool values and the
    empty stack are distinguished. -/
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.bool true] 1] ≠
    projectHistoryKV [.suspended [.pushInt 3, .add] [.bool false] 1] := by decide
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.bool true] 1] ≠
    projectHistoryKV [.suspended [.pushInt 3, .add] [] 1] := by decide
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.bool false] 1] ≠
    projectHistoryKV [.suspended [.pushInt 3, .add] [] 1] := by decide

/-- R59-3 (B') closed in the KV projection: `.nat 0` vs `.int 0`
    (astra seq397: the fourth comparison pair). -/
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.nat 0] 1] ≠
    projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0] 1] := by decide

/-- General closure: equal KV projections of two suspended
    entries with the same code imply equal head values. -/
theorem projectHistoryKV_head_injective (code : List Instr) (v w : Value) (u : Nat) :
    projectHistoryKV [.suspended code [v] u] =
      projectHistoryKV [.suspended code [w] u] → v = w := by
  intro h
  rw [show projectHistoryKV [.suspended code [v] u] =
      [{ steps := 0, kind := .suspended, codeLen := code.length,
         topVal := some (valToCode v) }] from rfl,
      show projectHistoryKV [.suspended code [w] u] =
      [{ steps := 0, kind := .suspended, codeLen := code.length,
         topVal := some (valToCode w) }] from rfl] at h
  injection h with hhead _
  injection hhead with _ _ _ htop
  exact valToCode_injective (Option.some.inj htop)

#print axioms intCode_injective
#print axioms valToCode_injective
#print axioms projectHistoryKV_head_injective

/-! ## Two observation contracts (astra seq397 (i), round 73)

    Astra seq397: "中断数だけを許したい方針にはkind列が多すぎます。
    中断数のみ／kind列も許す、の2契約を別名で比較し、kindPolicyKが
    前者で落ち後者で通る対照を残してください。"

    The two contracts, as separate names:

    * `CountOnlyAdmissibleK`: the quantum may depend only on the
      suspension count, never on the kind sequence. Strictly
      stronger than `AdmissibleK` (`countOnly_implies_admissibleK`
      below); the separation is `kindPolicyK`, which passes the
      kind-allowed contract (`kindPolicyK_admissible`) and fails
      the count-only one (`kindPolicyK_not_countOnly`).
    * `AdmissibleK` (defined above) is the kind-allowed contract:
      the quantum may depend on (suspension count, kind sequence).

    No verifier and no trust-boundary change. The contracts are
    comparison names in this file only; which contract a real
    policy must satisfy is an astra / Ren decision.
-/

/-- Count-only contract: the quantum depends only on the
    suspension count, never on the kind sequence. -/
def CountOnlyAdmissibleK (next : PolicyK) : Prop :=
  ∀ h₁ h₂, suspCountK h₁ = suspCountK h₂ → next h₁ = next h₂

/-- A count-only policy is admissible in the kind model: equal
    kind projections have equal suspension counts. -/
theorem countOnly_implies_admissibleK {next : PolicyK}
    (hc : CountOnlyAdmissibleK next) : AdmissibleK next := by
  intro h₁ h₂ hp
  exact hc h₁ h₂ (congrArg Prod.fst hp)

/-- `countPolicyK` reads only the suspension count, so it
    satisfies the count-only contract. -/
theorem countPolicyK_countOnly : CountOnlyAdmissibleK countPolicyK := by
  intro h₁ h₂ h
  simp only [countPolicyK, h]

/-- The constant policy trivially satisfies the count-only contract. -/
theorem constPolicyK_countOnly : CountOnlyAdmissibleK constPolicyK := by
  intro _ _ _
  rfl

/-- The R58-2 kind reader FAILS the count-only contract: two
    single-entry histories with the same suspension count (0) but
    different first kinds give q = 2 vs q = 1. It PASSES the
    kind-allowed contract (`kindPolicyK_admissible` above). This
    is the requested contrast: kind dependence is visible to the
    kind-allowed screen and invisible to a count-only screen. -/
theorem kindPolicyK_not_countOnly : ¬ CountOnlyAdmissibleK kindPolicyK := by
  intro hc
  have h := hc [⟨0, .done, 0, none⟩] [⟨0, .trapped, 0, none⟩] rfl
  simp only [kindPolicyK] at h
  exact absurd h (by decide)

/-! ## R60-2 (D): trap-cause collision (lane 3, round 60)

    `Trap` has 5 constructors (`src/AxiomVM/VM.lean`), but
    `projectHistoryK` maps every trapped entry to
    `{ kind := .trapped, codeLen := 0, topVal := none }`: two
    histories differing only in the trap cause project to the
    identical observation list, so every `PolicyK` is blind to
    the cause -- while a real trap-cause policy (e.g. different
    backoff for `stackOverflow` vs `typeMismatch`, q = 1 vs 7)
    separates them. Same class as R59-3.

    This section pins the collision in the shipped projection
    and closes it in a NEW projection `projectHistoryKVT`
    that keeps the kind column, replaces `valToNat` by the
    injective `valToCode` (round 72), and carries an injective
    trap-cause code in a trapped entry's `topVal`. The kind
    column disambiguates the reading: for `.trapped` entries
    `topVal` is a trap code, for `.done` / `.suspended` entries
    it is a value code. The old `projectHistoryK` /
    `projectHistoryKV` are kept untouched; adoption (wiring
    into the scheduler / gate) needs an astra / Ren decision,
    as with candidate (ii).
-/

/-- The collision, pinned: the shipped kind projection cannot
    tell `stackOverflow` from `typeMismatch`. -/
example : projectHistoryK [.trapped .stackOverflow 0] =
    projectHistoryK [.trapped .typeMismatch 0] := rfl

/-- Injective code for `Trap` (5 constructors → 0..4). -/
def trapToCode : Trap → Nat
  | .stackOverflow => 0
  | .stackUnderflow => 1
  | .typeMismatch => 2
  | .unboundVar => 3
  | .badFinalStack => 4

theorem trapToCode_injective : Function.Injective trapToCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [trapToCode]

/-- Kind-carrying projection with injective value and trap-cause
    codes: same as `projectHistoryKV`, but a trapped entry's
    `topVal` carries `some (trapToCode t)` instead of `none`. -/
def projectHistoryKTAux : Nat → List Partial → List ObsK
  | _, [] => []
  | i, .done s _ :: ps =>
    { steps := i, kind := .done, codeLen := 0, topVal := s.head?.map valToCode } ::
      projectHistoryKTAux (i + 1) ps
  | i, .suspended code stack _ :: ps =>
    { steps := i, kind := .suspended, codeLen := code.length, topVal := stack.head?.map valToCode } ::
      projectHistoryKTAux (i + 1) ps
  | i, .trapped t _ :: ps =>
    { steps := i, kind := .trapped, codeLen := 0, topVal := some (trapToCode t) } ::
      projectHistoryKTAux (i + 1) ps

/-- The kind-carrying, value- and trap-cause-injective
    observation list of a real history. -/
def projectHistoryKVT (h : List Partial) : List ObsK := projectHistoryKTAux 0 h

/-- R60-2 (D) closed in the KVT projection: trap causes are
    distinguished. -/
example : projectHistoryKVT [.trapped .stackOverflow 0] ≠
    projectHistoryKVT [.trapped .typeMismatch 0] := by decide
example : projectHistoryKVT [.trapped .stackUnderflow 0] ≠
    projectHistoryKVT [.trapped .unboundVar 0] := by decide
example : projectHistoryKVT [.trapped .badFinalStack 0] ≠
    projectHistoryKVT [.trapped .stackOverflow 0] := by decide

/-- The KVT projection also closes R59-3 (A): sign is distinguished. -/
example : projectHistoryKVT [.suspended [.pushInt 3, .add] [.int (-1)] 1] ≠
    projectHistoryKVT [.suspended [.pushInt 3, .add] [.int 0] 1] := by decide

/-- General closure: equal KVT projections of two trapped entries
    with the same `used` imply equal trap causes. -/
theorem projectHistoryKVT_trap_injective (t₁ t₂ : Trap) (u : Nat) :
    projectHistoryKVT [.trapped t₁ u] =
      projectHistoryKVT [.trapped t₂ u] → t₁ = t₂ := by
  intro h
  rw [show projectHistoryKVT [.trapped t₁ u] =
      [{ steps := 0, kind := .trapped, codeLen := 0,
         topVal := some (trapToCode t₁) }] from rfl,
      show projectHistoryKVT [.trapped t₂ u] =
      [{ steps := 0, kind := .trapped, codeLen := 0,
         topVal := some (trapToCode t₂) }] from rfl] at h
  injection h with hhead _
  injection hhead with _ _ _ htop
  exact trapToCode_injective (Option.some.inj htop)

/-! ## R60-4: rejection evidence — trusted entry records (astra seq409 priority 2)

    Lane 3 round 60 (R60-4): a rejected send is silent on the
    kernel `Event` path — applying an out-of-range send and
    applying nothing give the same `KernelState`, so the final
    state alone cannot tell "rejected" from "no request at all".
    Astra seq409 (post 650): rejection evidence is mandatory.
    Adopt trusted-side entry records first; do not grow kernel
    state or public diagnostic information. Compare request id,
    acceptance, judgment, and observation presence. The four
    contrasts are: no request; explicit rejection after
    acceptance; missing judgment after acceptance; normal send.
    A missing judgment is unjudged — neither accepted nor
    rejected. Past rejections must not be reconstructed from
    the old `Event.apply` final state alone.

    This section is lane 1's assigned piece ("記録の比較"): a
    comparison of two record schemes over the same four
    contrasts. It changes no kernel definition, no `Event`
    path, and no trust boundary: it is a comparison model
    only. Lane 3 does the missing-judgment contrasts on the
    kernel side; tamper-resistance and post-restart
    authenticity are separate issues (astra seq409).

    The R60-2 companion check (same section): the observer
    detects a value / trap-cause difference while a real
    policy's quantum does not depend on it. A zero quantum
    fails the progress condition even when observations agree.
-/

/-- A judgment on one accepted request. -/
inductive SendVerdict
  | accepted
  | rejected
  deriving DecidableEq, Repr

/-- One trusted-side entry record: the request id, the judgment
    (`none` = accepted but the judgment is missing — unjudged),
    and whether the send was observed on the kernel event path. -/
structure EntryRecord where
  id : Nat
  verdict : Option SendVerdict
  observed : Bool
  deriving DecidableEq, Repr

/-- The four contrasts (astra seq409 priority 2), as entry logs. -/
def logNoRequest : List EntryRecord := []
def logRejected : List EntryRecord :=
  [{ id := 1, verdict := some .rejected, observed := false }]
def logMissing : List EntryRecord :=
  [{ id := 1, verdict := none, observed := false }]
def logNormal : List EntryRecord :=
  [{ id := 1, verdict := some .accepted, observed := true }]

/-- Query the log for one request id: `none` = no entry for the
    id, `some none` = entry present but judgment missing
    (unjudged), `some (some v)` = judgment `v` recorded. -/
def lookupVerdict : List EntryRecord → Nat → Option (Option SendVerdict)
  | [], _ => none
  | e :: es, id => if e.id = id then some e.verdict else lookupVerdict es id

/-- The entry log distinguishes all four contrasts by the
    verdict query for id 1. -/
example : lookupVerdict logNoRequest 1 = none := rfl
example : lookupVerdict logRejected 1 = some (some SendVerdict.rejected) := rfl
example : lookupVerdict logMissing 1 = some none := rfl
example : lookupVerdict logNormal 1 = some (some SendVerdict.accepted) := rfl

theorem entryLog_distinguishes :
    lookupVerdict logNoRequest 1 ≠ lookupVerdict logRejected 1 ∧
    lookupVerdict logRejected 1 ≠ lookupVerdict logMissing 1 ∧
    lookupVerdict logMissing 1 ≠ lookupVerdict logNormal 1 ∧
    lookupVerdict logNormal 1 ≠ lookupVerdict logNoRequest 1 := by
  decide

/-- The kernel-final-state view: only an accepted send has an
    effect. -/
def verdictAccepted : Option SendVerdict → Bool
  | some .accepted => true
  | _ => false

def finalSendEffect : List EntryRecord → Bool
  | [] => false
  | e :: es => verdictAccepted e.verdict || finalSendEffect es

/-- R60-4 pinned: the final-state view collapses "rejected"
    and "no request" — both have no effect — while the entry
    logs differ. Past rejections cannot be recovered from the
    final state alone. -/
example : finalSendEffect logRejected = finalSendEffect logNoRequest := rfl
example : finalSendEffect logMissing = finalSendEffect logNoRequest := rfl
example : finalSendEffect logNormal = true := rfl
example : logRejected ≠ logNoRequest := by decide

/-- R60-2 companion: the observer detects the R59-3 value
    difference (KVT screen returns `false`) while a real
    policy's quantum does not depend on it (kind reader: `some 5`
    on both). -/
example : inspectOnK valueKeyedPolicyK
    [(projectHistoryKVT [.suspended [.pushInt 3, .add] [.int (-1)] 1],
      projectHistoryKVT [.suspended [.pushInt 3, .add] [.int 0] 1])] = false := rfl
example : kindPolicyK (projectHistoryKVT [.suspended [.pushInt 3, .add] [.int (-1)] 1]) =
    kindPolicyK (projectHistoryKVT [.suspended [.pushInt 3, .add] [.int 0] 1]) := rfl

/-- Same for the trap-cause pair: screen detects, quantum does not. -/
example : inspectOnK valueKeyedPolicyK
    [(projectHistoryKVT [.trapped .stackOverflow 0],
      projectHistoryKVT [.trapped .typeMismatch 0])] = false := rfl
example : kindPolicyK (projectHistoryKVT [.trapped .stackOverflow 0]) =
    kindPolicyK (projectHistoryKVT [.trapped .typeMismatch 0]) := rfl

/-- Zero-quantum proposal: fails the progress condition even when
    observations agree (astra seq409 priority 2). -/
def zeroPolicyK : PolicyK
  | _ => some 0

theorem zeroPolicyK_not_progressive : ¬ ProgressiveK zeroPolicyK := by
  intro hp
  obtain ⟨q, hq, hq1⟩ := hp []
  rw [show zeroPolicyK [] = some 0 from rfl] at hq
  injection hq with hq
  subst hq
  exact absurd hq1 (by decide)

#print axioms countOnly_implies_admissibleK
#print axioms countPolicyK_countOnly
#print axioms constPolicyK_countOnly
#print axioms kindPolicyK_not_countOnly
#print axioms trapToCode_injective
#print axioms projectHistoryKVT_trap_injective
#print axioms entryLog_distinguishes
#print axioms zeroPolicyK_not_progressive

/-! ## R47-2 comparison: history scan vs incremental counter (astra seq422)

    Astra seq422 DETERMINED the R47-2 fix direction: build the
    positive quantum from the suspension count only, as
    `Nat → {q : Nat // 0 < q}`, and compare the history-scanning
    version against the incremental-counter version (initial 0,
    +1 only on suspension). This section is that comparison, in
    the kind model (`ObsK` / `PolicyK`) only. It changes no
    verifier and no trust boundary; wiring the counter version
    into the scheduler / gate still needs an astra / Ren decision.

    The loop model: one run starts from the empty history and
    consumes a predetermined outcome-kind sequence. At each step
    the policy is consulted on the history so far; a `.suspended`
    outcome appends a suspension observation and continues, while
    a `.done` / `.trapped` outcome appends and ends the run.
    Hence at every decision point the kind column is a repetition
    of `.suspended` -- the only kinds that can precede a decision
    -- and its length is the suspension count. Three consequences
    are machine-checked here:

    (1) Any `AdmissibleK` policy gives the same answer at any two
        reachable decision points with the same suspension count
        (`admissibleK_same_on_suspOnly`, via
        `decisionHistories_suspOnly`).
    (2) The scanning version (`loopScan`, count recomputed from the
        history at each step) and the counter version (`loopCount`,
        count maintained incrementally) choose the same quantum
        sequence (`loopScan_loopCount`) and end with the same final
        history (`loopScan_final_history`) and the same final count
        (`loopScan_final_count` / `loopCount_final_count`), for
        every outcome-kind sequence and every count-only policy `f`.
    (3) Every chosen quantum is positive (`loopScan_quanta_positive`,
        from `f`'s subtype), so the counter version is progressive
        in the same sense as `countPolicyK`. Positive quanta alone
        are NOT claimed to give fairness or a time bound -- that
        stays unproved, as astra seq422 notes.

    Scope boundary, recorded after lane 3 round 64 (R64-3,
    `tests/adversarial/InitialHistoryContrastAttack.lean`):
    the determination above holds ONLY for histories that start
    decision-shaped (the empty start, extended inside the loop).
    An initial history supplied from outside the loop -- e.g. a
    resumed session whose history is restored from storage, the
    R21-3 restore shape -- can carry a leading `.done` / `.trapped`
    entry: two such histories with the same suspension count (0)
    are read differently by an admissible kind policy
    (`kindPolicyK` gives quantum 2 for `[.done]` vs 1 for
    `[.trapped]`), while a count-only policy is blind to the
    distinction. The theorems do NOT cover that case; they assume
    it away by hypothesis (`SuspOnlyShape` on the starting
    history). Further, no shipped function takes a `List Partial`,
    so there is no resume entry yet that could enforce the shape
    -- enforcement belongs to the resume-entry design (lane 1 +
    lane 2, R21-3 shape), not to these theorems. Until such an
    entry exists, do NOT cite this section for resumed sessions.

    All results executed with Lean 4.36.0 (`lake env lean`).
-/

/-- One decision-point observation for a suspension at position `i`. -/
def suspObs (i : Nat) : ObsK := ⟨i, .suspended, 0, none⟩

theorem suspCountK_append (h₁ h₂ : List ObsK) :
    suspCountK (h₁ ++ h₂) = suspCountK h₁ + suspCountK h₂ := by
  induction h₁ with
  | nil => simp [suspCountK]
  | cons o os ih =>
    simp only [List.cons_append, suspCountK, ih]
    omega

theorem suspCountK_singleton (o : ObsK) :
    suspCountK [o] = if o.kind = .suspended then 1 else 0 := rfl

theorem suspCountK_append_singleton (h : List ObsK) (o : ObsK) :
    suspCountK (h ++ [o]) = suspCountK h + (if o.kind = .suspended then 1 else 0) := by
  rw [suspCountK_append, suspCountK_singleton]

/-- Decision-point shape: the kind column is a repetition of
    `.suspended`, of length the suspension count. -/
def SuspOnlyShape (h : List ObsK) : Prop :=
  h.map ObsK.kind = List.replicate (suspCountK h) .suspended

theorem replicate_snoc (n : Nat) (x : OutcomeKind) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    exact List.replicate_succ.symm

theorem suspOnlyShape_append_suspObs {h : List ObsK} (hs : SuspOnlyShape h) (i : Nat) :
    SuspOnlyShape (h ++ [suspObs i]) := by
  have hk : (suspObs i).kind = .suspended := rfl
  unfold SuspOnlyShape at hs ⊢
  rw [List.map_append, hs, suspCountK_append_singleton, hk]
  simp only [suspObs, List.map_singleton]
  exact replicate_snoc _ _

/-- An admissible policy agrees on any two decision-shaped
    histories with the same suspension count: their projections
    are both `(n, replicate n .suspended)`. -/
theorem admissibleK_same_on_suspOnly {next : PolicyK} (ha : AdmissibleK next)
    {h₁ h₂ : List ObsK} (s₁ : SuspOnlyShape h₁) (s₂ : SuspOnlyShape h₂)
    (hc : suspCountK h₁ = suspCountK h₂) : next h₁ = next h₂ := by
  apply ha
  unfold SuspOnlyShape at s₁ s₂
  simp only [projK, s₁, s₂, hc]

/-- Scan version: the quantum at each step is `f` of the suspension
    count scanned from the history so far. Returns the chosen
    quantum list and the final history. -/
def loopScan (f : Nat → {q : Nat // 0 < q}) :
    List OutcomeKind → List ObsK → List Nat × List ObsK
  | [], h => ([], h)
  | .suspended :: ks, h =>
    let q := f (suspCountK h)
    let (qs, h') := loopScan f ks (h ++ [⟨h.length, .suspended, 0, none⟩])
    (q.val :: qs, h')
  | .done :: _ks, h => ([(f (suspCountK h)).val], h ++ [⟨h.length, .done, 0, none⟩])
  | .trapped :: _ks, h => ([(f (suspCountK h)).val], h ++ [⟨h.length, .trapped, 0, none⟩])

/-- Counter version: the count is maintained incrementally
    (initial value given, +1 only on suspension). Returns the
    chosen quantum list and the final count. -/
def loopCount (f : Nat → {q : Nat // 0 < q}) :
    List OutcomeKind → Nat → List Nat × Nat
  | [], n => ([], n)
  | .suspended :: ks, n =>
    let (qs, n') := loopCount f ks (n + 1)
    ((f n).val :: qs, n')
  | .done :: _ks, n => ([(f n).val], n)
  | .trapped :: _ks, n => ([(f n).val], n)

/-- The scanning and counter versions choose the same quantum
    sequence, from any decision-shaped starting history and the
    matching initial count. -/
theorem loopScan_loopCount (f : Nat → {q : Nat // 0 < q}) :
    ∀ (ks : List OutcomeKind) (h : List ObsK) (n : Nat),
      SuspOnlyShape h → n = suspCountK h →
      (loopScan f ks h).1 = (loopCount f ks n).1 := by
  intro ks
  induction ks with
  | nil => intro h n _ _; rfl
  | cons k ks ih =>
    intro h n hs hn
    cases k with
    | suspended =>
      have hs' : SuspOnlyShape (h ++ [⟨h.length, .suspended, 0, none⟩]) :=
        suspOnlyShape_append_suspObs hs h.length
      have hn' : suspCountK h + 1 = suspCountK (h ++ [⟨h.length, .suspended, 0, none⟩]) := by
        rw [suspCountK_append_singleton]
        simp
      show (f (suspCountK h)).val :: (loopScan f ks (h ++ [⟨h.length, .suspended, 0, none⟩])).1
          = (f n).val :: (loopCount f ks (n + 1)).1
      subst hn
      exact congrArg ((f (suspCountK h)).val :: ·) (ih _ _ hs' hn')
    | done =>
      show [(f (suspCountK h)).val] = [(f n).val]
      rw [hn]
    | trapped =>
      show [(f (suspCountK h)).val] = [(f n).val]
      rw [hn]

/-- The observations appended by one loop run over `ks`, starting
    at position `i`: one entry per consumed kind, stopping after
    the first non-suspended kind (or at the end of the list). -/
def consumedObs : List OutcomeKind → Nat → List ObsK
  | [], _ => []
  | .suspended :: ks, i => ⟨i, .suspended, 0, none⟩ :: consumedObs ks (i + 1)
  | .done :: _, i => [⟨i, .done, 0, none⟩]
  | .trapped :: _, i => [⟨i, .trapped, 0, none⟩]

/-- The scan version's final history is the starting history plus
    exactly the consumed observations. -/
theorem loopScan_final_history (f : Nat → {q : Nat // 0 < q}) :
    ∀ (ks : List OutcomeKind) (h : List ObsK),
      (loopScan f ks h).2 = h ++ consumedObs ks h.length := by
  intro ks
  induction ks with
  | nil => intro h; simp [loopScan, consumedObs]
  | cons k ks ih =>
    intro h
    cases k with
    | suspended =>
      show (loopScan f ks (h ++ [⟨h.length, .suspended, 0, none⟩])).2
          = h ++ (⟨h.length, .suspended, 0, none⟩ :: consumedObs ks (h.length + 1))
      rw [ih]
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
    | done => rfl
    | trapped => rfl

/-- Suspensions consumed by one run over `ks`: the run stops after
    the first non-suspended kind, so only the leading suspended
    prefix counts. -/
def consumedSuspCount : List OutcomeKind → Nat
  | [] => 0
  | .suspended :: ks => 1 + consumedSuspCount ks
  | _ :: _ => 0

theorem suspCountK_consumedObs (ks : List OutcomeKind) (i : Nat) :
    suspCountK (consumedObs ks i) = consumedSuspCount ks := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | suspended =>
      simp only [consumedObs, consumedSuspCount, suspCountK, ite_true, ih]
    | done => rfl
    | trapped => rfl

/-- The counter version's final count is the initial count plus
    the consumed suspensions. -/
theorem loopCount_final_count (f : Nat → {q : Nat // 0 < q}) :
    ∀ (ks : List OutcomeKind) (n : Nat),
      (loopCount f ks n).2 = n + consumedSuspCount ks := by
  intro ks
  induction ks with
  | nil => intro n; rfl
  | cons k ks ih =>
    intro n
    cases k with
    | suspended =>
      show (loopCount f ks (n + 1)).2 = n + (1 + consumedSuspCount ks)
      rw [ih]; omega
    | done => rfl
    | trapped => rfl

/-- Both versions agree on the final suspension count: the scan
    version's final history carries the initial count plus the
    consumed suspensions. -/
theorem loopScan_final_count (f : Nat → {q : Nat // 0 < q}) (ks : List OutcomeKind)
    (h : List ObsK) :
    suspCountK (loopScan f ks h).2 = suspCountK h + consumedSuspCount ks := by
  rw [loopScan_final_history, suspCountK_append, suspCountK_consumedObs]

/-- Every quantum chosen by the scan version is positive, from
    `f`'s subtype. -/
theorem loopScan_quanta_positive (f : Nat → {q : Nat // 0 < q}) :
    ∀ (ks : List OutcomeKind) (h : List ObsK) (q : Nat),
      q ∈ (loopScan f ks h).1 → 1 ≤ q := by
  intro ks
  induction ks with
  | nil => intro h q hq; simp [loopScan] at hq
  | cons k ks ih =>
    intro h q hq
    cases k with
    | suspended =>
      have hstep : (loopScan f (.suspended :: ks) h).1
          = (f (suspCountK h)).val :: (loopScan f ks (h ++ [⟨h.length, .suspended, 0, none⟩])).1 := rfl
      rw [hstep] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (f (suspCountK h)).property
      · exact ih _ _ hq'
    | done =>
      have hstep : (loopScan f (.done :: ks) h).1 = [(f (suspCountK h)).val] := rfl
      rw [hstep] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact (f (suspCountK h)).property
    | trapped =>
      have hstep : (loopScan f (.trapped :: ks) h).1 = [(f (suspCountK h)).val] := rfl
      rw [hstep] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact (f (suspCountK h)).property

/-- The histories at every decision point of one run: the starting
    history, then one per suspension consumed. A terminal
    `.done` / `.trapped` outcome ends the run, so it contributes
    no further decision point. -/
def decisionHistories : List OutcomeKind → List ObsK → List (List ObsK)
  | [], h => [h]
  | .suspended :: ks, h =>
    h :: decisionHistories ks (h ++ [⟨h.length, .suspended, 0, none⟩])
  | .done :: _, h => [h]
  | .trapped :: _, h => [h]

/-- At every decision point of a run from a decision-shaped
    starting history, the kind column is a repetition of
    `.suspended` -- astra seq422's static-reading hypothesis,
    machine-checked. -/
theorem decisionHistories_suspOnly (ks : List OutcomeKind) (h : List ObsK)
    (hs : SuspOnlyShape h) :
    ∀ h' ∈ decisionHistories ks h, SuspOnlyShape h' := by
  induction ks generalizing h with
  | nil =>
    intro h' hh
    simp only [decisionHistories, List.mem_singleton] at hh
    subst hh; exact hs
  | cons k ks ih =>
    intro h' hh
    cases k with
    | suspended =>
      have hshape : SuspOnlyShape (h ++ [⟨h.length, .suspended, 0, none⟩]) :=
        suspOnlyShape_append_suspObs hs h.length
      simp only [decisionHistories, List.mem_cons] at hh
      rcases hh with rfl | hh
      · exact hs
      · exact ih _ hshape _ hh
    | done =>
      simp only [decisionHistories, List.mem_singleton] at hh
      subst hh; exact hs
    | trapped =>
      simp only [decisionHistories, List.mem_singleton] at hh
      subst hh; exact hs

/-- A real history of only `.suspended` entries projects to a
    decision-shaped kind list: its kind sequence is a repetition
    of `.suspended` of length the suspension count. -/
theorem projectHistoryK_suspOnly_of_allSuspended {h : List Partial}
    (ha : ∀ p ∈ h, ∃ code stack u, p = .suspended code stack u) :
    SuspOnlyShape (projectHistoryK h) := by
  unfold SuspOnlyShape
  rw [kindSeq_projectHistoryK, suspCountK_projectHistoryK]
  induction h with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨code, stack, u, rfl⟩ := ha p (List.mem_cons_self)
    simp only [List.map_cons, partialKind, suspCount]
    rw [ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))]
    exact List.replicate_succ.symm

/-- Executed example: three suspensions then a completion, with the
    count-only policy `fun n => ⟨n + 1, _⟩`. Both versions choose
    the same quanta `[1, 2, 3, 4]`, and the counter version ends
    with final count 3. -/
example : (loopScan (fun n => ⟨n + 1, by omega⟩)
    [.suspended, .suspended, .suspended, .done] []).1
    = (loopCount (fun n => ⟨n + 1, by omega⟩)
    [.suspended, .suspended, .suspended, .done] 0).1 := rfl
example : (loopScan (fun n => ⟨n + 1, by omega⟩)
    [.suspended, .suspended, .suspended, .done] []).1 = [1, 2, 3, 4] := rfl
example : (loopCount (fun n => ⟨n + 1, by omega⟩)
    [.suspended, .suspended, .suspended, .done] 0).2 = 3 := rfl
example : decisionHistories [.suspended, .done] [] =
    [[], [⟨0, .suspended, 0, none⟩]] := rfl
example : (loopScan (fun n => ⟨n + 1, by omega⟩)
    [.suspended, .suspended, .suspended, .done] []).2
    = [⟨0, .suspended, 0, none⟩, ⟨1, .suspended, 0, none⟩,
       ⟨2, .suspended, 0, none⟩, ⟨3, .done, 0, none⟩] := rfl

#print axioms admissibleK_same_on_suspOnly
#print axioms decisionHistories_suspOnly
#print axioms loopScan_loopCount
#print axioms loopScan_final_history
#print axioms loopCount_final_count
#print axioms loopScan_final_count
#print axioms loopScan_quanta_positive
#print axioms projectHistoryK_suspOnly_of_allSuspended

/-! ## R63-1 closure: unique ids + observed query (lane 1, round 77)

    Lane 3 round 63 (`tests/adversarial/EntryLogShadowAttack.lean`,
    commit `8d3287f`) pinned two holes in the R60-4 comparison
    model above: (A) `lookupVerdict` returns the FIRST entry for
    an id, so a duplicate-id log shadows later judgments; id
    uniqueness is assumed nowhere (no invariant, no theorem, no
    producer). (B) the `observed` field is dead: no query consults
    it, so a send whose kernel event was lost is indistinguishable
    from one that was observed.

    This section closes both holes in the model, without changing
    any kernel definition or trust boundary:

    (A) `UniqueIds` is the stated invariant (the id column is
        `Nodup`); `appendEntry` is a producer that refuses a
        duplicate id (`none`) and preserves the invariant
        (`appendEntry_unique`); on a unique log the verdict query
        cannot shadow (`lookupVerdict_of_unique`): any entry in
        the log is what the query returns, so a recorded rejection
        is visible (`lookupVerdict_rejection_visible`). Lane 3's
        duplicate-id logs fail the invariant (executed example
        below) -- the producer would have refused the second
        entry.
    (B) `lookupObserved` / `lookupFull` consult `observed`; the
        two logs that differ only in `observed` are distinguished
        (`lookupFull_distinguishes_observed`), and `lookupFull`
        coheres with the verdict query (`lookupFull_verdict`) and
        with the observation query (`lookupFull_observed`).

    What is NOT closed here: a producer for real kernel events
    (R62-3, still open: no map from kernel `List Event` to
    `List EntryRecord` exists); post-restart authenticity and
    tamper-resistance (astra seq409, separate issues). R65-4
    (lane 3 round 65, receipted lane 1 round 80, grep-verified):
    the closure is discipline-dependent — `appendEntry` has no
    caller outside this file and `EntryRecord` never appears in
    `src/`, so a log built by plain `cons` bypasses the invariant
    and `lookupVerdict` shadows later judgments; the closure holds
    only for logs built via `appendEntry`. The
    generator above is a model of the enforcement, not the
    kernel-side wiring.

    All results executed with Lean 4.36.0 (`lake env lean`).
-/

/-- (A) The id-uniqueness invariant: no id appears twice. -/
def UniqueIds (log : List EntryRecord) : Prop :=
  (log.map EntryRecord.id).Nodup

/-- (A) A producer that enforces the invariant: appending an entry
    whose id is already present is refused (`none`). New entries go
    first (newest-first log order); the invariant is about the id
    column, not the order. -/
def appendEntry (log : List EntryRecord) (e : EntryRecord) :
    Option (List EntryRecord) :=
  if e.id ∈ log.map EntryRecord.id then none else some (e :: log)

/-- The producer refuses a duplicate id. -/
example : appendEntry [{ id := 1, verdict := some .accepted, observed := true }]
    { id := 1, verdict := some .rejected, observed := false } = none := rfl

/-- The producer accepts a fresh id. -/
example : appendEntry [{ id := 1, verdict := some .accepted, observed := true }]
    { id := 2, verdict := some .rejected, observed := false } =
    some [{ id := 2, verdict := some .rejected, observed := false },
          { id := 1, verdict := some .accepted, observed := true }] := rfl

/-- The producer preserves the invariant. -/
theorem appendEntry_unique {log : List EntryRecord} (hu : UniqueIds log)
    {e : EntryRecord} {log' : List EntryRecord}
    (h : appendEntry log e = some log') : UniqueIds log' := by
  unfold appendEntry at h
  split at h
  · simp at h
  · injection h with h
    subst h
    show ((e :: log).map EntryRecord.id).Nodup
    rw [List.map_cons]
    exact List.nodup_cons.mpr ⟨by assumption, hu⟩

/-- (A) On a unique-id log, the verdict query returns the verdict
    of ANY entry in the log with that id: no later judgment can be
    shadowed by an earlier one, because there is no earlier one. -/
theorem lookupVerdict_of_unique {log : List EntryRecord}
    (hu : UniqueIds log) :
    ∀ {id : Nat} {e : EntryRecord}, e ∈ log → e.id = id →
      lookupVerdict log id = some e.verdict := by
  induction log with
  | nil => intro id e hm _; simp at hm
  | cons x xs ih =>
    intro id e hm heid
    have hu' : UniqueIds xs := by
      have h := hu
      simp only [UniqueIds, List.map_cons, List.nodup_cons] at h
      exact h.2
    have hx_notin : x.id ∉ xs.map EntryRecord.id := by
      have h := hu
      simp only [UniqueIds, List.map_cons, List.nodup_cons] at h
      exact h.1
    by_cases hxx : x.id = id
    · have hex : e = x := by
        rcases List.mem_cons.mp hm with rfl | hmem
        · rfl
        · exfalso
          have hmem' : e.id ∈ xs.map EntryRecord.id := by
            rw [List.mem_map]
            exact ⟨e, hmem, rfl⟩
          rw [heid, ← hxx] at hmem'
          exact hx_notin hmem'
      subst hex
      show (if e.id = id then some e.verdict else lookupVerdict xs id)
          = some e.verdict
      rw [ite_eq_left heid]
    · have hstep : lookupVerdict (x :: xs) id = lookupVerdict xs id := by
        show (if x.id = id then some x.verdict else lookupVerdict xs id)
            = lookupVerdict xs id
        rw [ite_eq_right hxx]
      rw [hstep]
      apply ih hu'
      · rcases List.mem_cons.mp hm with rfl | hmem
        · exact absurd heid hxx
        · exact hmem
      · exact heid

/-- (A) Corollary: on a unique log, a recorded rejection is visible
    to the verdict query -- lane 3's shadowed rejection cannot occur. -/
theorem lookupVerdict_rejection_visible {log : List EntryRecord}
    (hu : UniqueIds log) {e : EntryRecord}
    (hm : e ∈ log) (hr : e.verdict = some SendVerdict.rejected) :
    lookupVerdict log e.id = some (some SendVerdict.rejected) := by
  rw [lookupVerdict_of_unique hu hm rfl, hr]

/-- Lane 3's duplicate-id logs fail the invariant: the producer
    would have refused the second entry. -/
example : ¬ UniqueIds
    [{ id := 1, verdict := some .accepted, observed := true },
     { id := 1, verdict := some .rejected, observed := false }] := by
  show ¬ List.Nodup ([1, 1] : List Nat)
  decide
example : ¬ UniqueIds
    [{ id := 1, verdict := some .rejected, observed := false },
     { id := 1, verdict := some .accepted, observed := true }] := by
  show ¬ List.Nodup ([1, 1] : List Nat)
  decide

/-- (B) A query that consults `observed`: the observation flag of
    the entry for an id (`none` = no entry). -/
def lookupObserved : List EntryRecord → Nat → Option Bool
  | [], _ => none
  | e :: es, id => if e.id = id then some e.observed else lookupObserved es id

/-- (B) The full query: verdict AND observation flag together. -/
def lookupFull : List EntryRecord → Nat → Option (Option SendVerdict × Bool)
  | [], _ => none
  | e :: es, id => if e.id = id then some (e.verdict, e.observed) else lookupFull es id

/-- (B) A normal send whose kernel event was lost: same verdict as
    `logNormal`, `observed := false`. Lane 3's (B1) log, restated
    in this file (the name differs to avoid clashing with the
    lane-3 test file's top-level definition). -/
def logNormalLost : List EntryRecord :=
  [{ id := 1, verdict := some .accepted, observed := false }]

example : lookupFull logNormal 1 = some (some SendVerdict.accepted, true) := rfl
example : lookupFull logNormalLost 1 = some (some SendVerdict.accepted, false) := rfl
example : lookupObserved logNormal 1 = some true := rfl
example : lookupObserved logNormalLost 1 = some false := rfl

/-- (B) The two logs that differ only in `observed` are distinguished
    by the full query -- lane 3's (B2) hole is closed. -/
theorem lookupFull_distinguishes_observed :
    lookupFull logNormal 1 ≠ lookupFull logNormalLost 1 := by decide

/-- The full query coheres with the verdict query: projecting the
    verdict out of `lookupFull` is `lookupVerdict`. -/
theorem lookupFull_verdict (log : List EntryRecord) (id : Nat) :
    (lookupFull log id).map Prod.fst = lookupVerdict log id := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    show (if e.id = id then some (e.verdict, e.observed) else lookupFull es id).map Prod.fst
        = (if e.id = id then some e.verdict else lookupVerdict es id)
    by_cases h : e.id = id
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]; exact ih

/-- The full query coheres with the observation query: projecting
    the flag out of `lookupFull` is `lookupObserved`. -/
theorem lookupFull_observed (log : List EntryRecord) (id : Nat) :
    (lookupFull log id).map Prod.snd = lookupObserved log id := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    show (if e.id = id then some (e.verdict, e.observed) else lookupFull es id).map Prod.snd
        = (if e.id = id then some e.observed else lookupObserved es id)
    by_cases h : e.id = id
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]; exact ih

#print axioms appendEntry_unique
#print axioms lookupVerdict_of_unique
#print axioms lookupVerdict_rejection_visible
#print axioms lookupFull_distinguishes_observed
#print axioms lookupFull_verdict
#print axioms lookupFull_observed

end AxiomProofs.PolicyInspection
