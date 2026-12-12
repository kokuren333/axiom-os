import AxiomLang.DeepMagnitude
import AxiomProofs.Bounded

/-!
# Deep magnitude: proofs

- The shallow `Value.magnitude`, when present, never exceeds the
  deep magnitude, so a deep check success implies a shallow check
  success on the same value.
- Every value reachable by lookup in an environment has deep
  magnitude at most the environment's, so a closure passing the
  deep check at `cap` captures only values whose (shallow)
  magnitude is within `cap` — the property the shallow check
  could not state for closures.
- `checkDeepMagnitude` succeeds exactly when the deep magnitude
  is within `cap`, and is monotone in `cap`.
- Counterexample: the shallow check passes (at `cap = 0`) a
  closure capturing `1`, which the deep check refuses.  This is
  the gap `Value.magnitude = none` for closures left open at
  value boundaries.
- `runClosedStepsBoundedDeep` success is
  `runClosedStepsBounded` success with the same value plus the
  deep bound, and is monotone in `cap`.

Not claimed: a heap/environment-size bound, or deep checking
inside `evalBounded` (see `src/AxiomLang/DeepMagnitude.lean`).
-/

namespace AxiomLang

/-- The shallow magnitude, when present, is at most the deep
magnitude. -/
theorem magnitude_le_deepMagnitude {τ : Ty} (v : Value τ)
    {m : Nat} (h : v.magnitude = some m) :
    m ≤ v.deepMagnitude := by
  cases v <;> simp [Value.magnitude, Value.deepMagnitude] at h ⊢ <;>
    omega

/-- Lookup never finds a value deeper than its environment. -/
theorem lookupV_deepMagnitude_le {Γ : List Ty} {τ : Ty}
    (x : Var Γ τ) (env : VEnv Γ) :
    (x.lookupV env).deepMagnitude ≤ env.deepMagnitude := by
  induction x with
  | zero =>
      cases env with
      | cons v env =>
          simp only [Var.lookupV, VEnv.deepMagnitude]
          exact Nat.le_max_left _ _
  | succ x ih =>
      cases env with
      | cons v env =>
          refine Nat.le_trans (ih env) ?_
          simp only [VEnv.deepMagnitude]
          exact Nat.le_max_right _ _

/-- A closure passing the deep check at `cap` captures only
values whose shallow magnitude is within `cap`. -/
theorem closure_captured_magnitude_le {Γ : List Ty} {σ τ : Ty}
    {env : VEnv Γ} {body : Expr (σ :: Γ) τ} {cap : Nat}
    (h : checkDeepMagnitude cap (.closure env body) =
      some (.closure env body))
    {ρ : Ty} (x : Var Γ ρ) {m : Nat}
    (hm : (x.lookupV env).magnitude = some m) :
    m ≤ cap := by
  have hcap : env.deepMagnitude ≤ cap := by
    unfold checkDeepMagnitude at h
    by_cases hc : (Value.closure env body).deepMagnitude ≤ cap
    · simpa [Value.deepMagnitude] using hc
    · simp [hc] at h
  exact Nat.le_trans
    (Nat.le_trans (magnitude_le_deepMagnitude _ hm)
      (lookupV_deepMagnitude_le x env)) hcap

/-- The deep check succeeds exactly on the value itself when its
deep magnitude is within `cap`. -/
theorem checkDeepMagnitude_eq_some_iff {τ : Ty} {cap : Nat}
    {v w : Value τ} :
    checkDeepMagnitude cap v = some w ↔
      w = v ∧ v.deepMagnitude ≤ cap := by
  unfold checkDeepMagnitude
  by_cases h : v.deepMagnitude ≤ cap <;> simp [h, eq_comm]

/-- The deep check refuses exactly when the deep magnitude
exceeds `cap`. -/
theorem checkDeepMagnitude_eq_none_iff {τ : Ty} {cap : Nat}
    {v : Value τ} :
    checkDeepMagnitude cap v = none ↔ cap < v.deepMagnitude := by
  unfold checkDeepMagnitude
  by_cases h : v.deepMagnitude ≤ cap
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

/-- Deep check success implies shallow check success on the
same value: the deep check is strictly the stronger gate. -/
theorem checkMagnitude_of_checkDeepMagnitude {τ : Ty} {cap : Nat}
    {v : Value τ}
    (h : checkDeepMagnitude cap v = some v) :
    checkMagnitude cap v = some v := by
  have hcap : v.deepMagnitude ≤ cap :=
    (checkDeepMagnitude_eq_some_iff.mp h).2
  unfold checkMagnitude
  cases hm : v.magnitude with
  | none => rfl
  | some m =>
      simp [Nat.le_trans (magnitude_le_deepMagnitude v hm) hcap]

/-- The deep check is monotone in `cap`. -/
theorem checkDeepMagnitude_mono {τ : Ty} {cap cap' : Nat}
    (hcap : cap ≤ cap') {v : Value τ}
    (h : checkDeepMagnitude cap v = some v) :
    checkDeepMagnitude cap' v = some v := by
  rw [checkDeepMagnitude_eq_some_iff] at h ⊢
  exact ⟨h.1, Nat.le_trans h.2 hcap⟩

/-- Counterexample for the shallow check: at `cap = 0` it passes
a closure capturing `1` (closures have no shallow magnitude),
while the deep check refuses the same closure. -/
theorem shallow_check_passes_capturing_closure :
    ∃ (v : Value (.arrow .nat .nat)),
      checkMagnitude 0 v = some v ∧
      checkDeepMagnitude 0 v = none :=
  ⟨.closure (.cons (.nat 1) .nil) (.var .zero), rfl, rfl⟩

/-- Success of the deep-bounded entry point is success of the
bounded entry point with the same value, plus the deep bound
on the returned value. -/
theorem runClosedStepsBoundedDeep_eq_some_iff
    {maxWeight budget cap : Nat} {τ : Ty} {r : Raw}
    {v : Value τ} :
    runClosedStepsBoundedDeep maxWeight budget cap τ r = some v ↔
      runClosedStepsBounded maxWeight budget cap τ r = some v ∧
      v.deepMagnitude ≤ cap := by
  unfold runClosedStepsBoundedDeep
  cases h : runClosedStepsBounded maxWeight budget cap τ r with
  | none => simp
  | some w =>
      simp only [Option.bind_some]
      constructor
      · intro hdeep
        have := checkDeepMagnitude_eq_some_iff.mp hdeep
        exact ⟨by rw [this.1], by rw [this.1]; exact this.2⟩
      · intro ⟨hv, hcap⟩
        injection hv with hv
        subst hv
        exact checkDeepMagnitude_eq_some_iff.mpr ⟨rfl, hcap⟩

/-- The deep-bounded entry point is monotone in `cap`: the same
`cap` feeds both the intermediate magnitude cap inside
`runClosedStepsBounded` (monotone by
`runClosedStepsBounded_mono`) and the deep output check
(monotone by `checkDeepMagnitude_mono`). -/
theorem runClosedStepsBoundedDeep_mono
    {maxWeight budget cap cap' : Nat} (hcap : cap ≤ cap')
    {τ : Ty} {r : Raw} {v : Value τ}
    (h : runClosedStepsBoundedDeep maxWeight budget cap τ r =
      some v) :
    runClosedStepsBoundedDeep maxWeight budget cap' τ r =
      some v := by
  have h' := runClosedStepsBoundedDeep_eq_some_iff.mp h
  apply runClosedStepsBoundedDeep_eq_some_iff.mpr
  refine ⟨?_, Nat.le_trans h'.2 hcap⟩
  have := runClosedStepsBounded_mono hcap h'.1 0
  simpa using this

end AxiomLang

#print axioms AxiomLang.magnitude_le_deepMagnitude
#print axioms AxiomLang.lookupV_deepMagnitude_le
#print axioms AxiomLang.closure_captured_magnitude_le
#print axioms AxiomLang.checkDeepMagnitude_eq_some_iff
#print axioms AxiomLang.checkMagnitude_of_checkDeepMagnitude
#print axioms AxiomLang.shallow_check_passes_capturing_closure
#print axioms AxiomLang.runClosedStepsBoundedDeep_eq_some_iff
#print axioms AxiomLang.runClosedStepsBoundedDeep_mono
