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

- The deep-magnitude invariant of `evalBounded`/`loopBounded`:
  from an environment within `cap`, every produced value is
  within `cap` deep, closures included — so no extra check at
  the `lam` node is needed inside a bounded run, and for
  closed programs `runClosedStepsBoundedDeep` agrees exactly
  with `runClosedStepsBounded`.  The deep check remains the
  gate for closures supplied from outside a run.

Not claimed: a heap/environment-size bound.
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

/-- Deep-magnitude invariant, evaluator and loop together, for
every budget up to the induction bound: if the environment's
deep magnitude is within `cap` (and, for the loop, the
accumulator's is), every value `evalBounded`/`loopBounded`
produces has deep magnitude within `cap`.  In particular a
closure created at a `lam` node captures an environment that
is already within `cap`, so the shallow check's blind spot
cannot be exploited from inside a bounded run; it matters
only for closures supplied from outside, whose environment
was never checked. -/
private theorem evalBounded_loopBounded_deep_le : ∀ (b : Nat),
    (∀ (cap m : Nat), m ≤ b →
      ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ),
      env.deepMagnitude ≤ cap →
      ∀ {v : Value τ} {r : {r : Nat // r ≤ m}},
      evalBounded cap m e env = some (v, r) →
      v.deepMagnitude ≤ cap) ∧
    (∀ (cap m : Nat), m ≤ b →
      ∀ {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
      (env : VEnv Γ), env.deepMagnitude ≤ cap →
      ∀ (k : Nat) {v w : Value τ} {r : {r : Nat // r ≤ m}},
      v.deepMagnitude ≤ cap →
      loopBounded cap body env k m v = some (w, r) →
      w.deepMagnitude ≤ cap) := by
  intro b
  induction b with
  | zero =>
      constructor
      · intro cap m hm Γ τ e env _ v r h
        obtain rfl : m = 0 := by omega
        cases e <;> simp [evalBounded] at h
      · intro cap m hm Γ τ body env _ k v w r hv h
        obtain rfl : m = 0 := by omega
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            have hw : w = x := (congrArg Prod.fst hxr).symm
            rw [hw]; exact hv
        | succ k => simp [loopBounded] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro cap m hm Γ τ e env henv v r h
        cases m with
        | zero => cases e <;> simp [evalBounded] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            cases e with
            | litNat k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, hmag⟩ := checkMagnitude_some hx
                have hv : v = .nat k := (congrArg Prod.fst hxr).symm
                rw [hv]
                exact hmag k rfl
            | litInt k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, hmag⟩ := checkMagnitude_some hx
                have hv : v = .int k := (congrArg Prod.fst hxr).symm
                rw [hv]
                exact hmag k.natAbs rfl
            | litBool k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                have hv : v = .bool k := (congrArg Prod.fst hxr).symm
                rw [hv]; exact Nat.zero_le _
            | var x =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨y, hy, hyr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hy
                have hv : v = x.lookupV env :=
                  (congrArg Prod.fst hyr).symm
                rw [hv]
                exact Nat.le_trans (lookupV_deepMagnitude_le x env) henv
            | lam body =>
                simp only [evalBounded] at h
                have hv : v = .closure env body :=
                  (congrArg Prod.fst (Option.some.inj h)).symm
                rw [hv]; exact henv
            | app f a =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hf, a₂, ha, hbody⟩ := h
                obtain ⟨vf, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨va, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hf ha hb₁ hb₂ hbody
                cases vf with
                | closure env' body =>
                    simp only [Option.map_eq_some_iff] at hbody
                    obtain ⟨x, hx, hxr⟩ := hbody
                    have henv' : env'.deepMagnitude ≤ cap :=
                      ihEval cap m hm' f env henv hf
                    have hva : va.deepMagnitude ≤ cap :=
                      ihEval cap b₁ (by omega) a env henv ha
                    have hcons : (VEnv.cons va env').deepMagnitude
                        ≤ cap := by
                      simp only [VEnv.deepMagnitude]
                      exact Nat.max_le.mpr ⟨hva, henv'⟩
                    have hx' := ihEval cap b₂ (by omega) body
                      (.cons va env') hcons hx
                    have hv : v = x.1 := (congrArg Prod.fst hxr).symm
                    rw [hv]; exact hx'
            | ite c t e =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                cases vc with
                | bool cond =>
                    cases cond with
                    | true =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        have hx' := ihEval cap b₁ (by omega) t env
                          henv hx
                        have hv : v = x.1 :=
                          (congrArg Prod.fst hxr).symm
                        rw [hv]; exact hx'
                    | false =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        have hx' := ihEval cap b₁ (by omega) e env
                          henv hx
                        have hv : v = x.1 :=
                          (congrArg Prod.fst hxr).symm
                        rw [hv]; exact hx'
            | add a b =>
                simp only [evalBounded, checkedAdd_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, hmag⟩ := checkMagnitude_some hw
                        have hv : v = .int (x + y) :=
                          (congrArg Prod.fst hwr).symm
                        rw [hv]
                        exact hmag (x + y).natAbs rfl
            | sub a b =>
                simp only [evalBounded, checkedSub_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, hmag⟩ := checkMagnitude_some hw
                        have hv : v = .int (x - y) :=
                          (congrArg Prod.fst hwr).symm
                        rw [hv]
                        exact hmag (x - y).natAbs rfl
            | mul a b =>
                simp only [evalBounded, checkedMul_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, hmag⟩ := checkMagnitude_some hw
                        have hv : v = .int (x * y) :=
                          (congrArg Prod.fst hwr).symm
                        rw [hv]
                        exact hmag (x * y).natAbs rfl
            | lt a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq] at hres
                        obtain ⟨rfl, -⟩ := hres
                        exact Nat.zero_le _
            | eqNat a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hres
                cases va with
                | nat x =>
                    cases vb with
                    | nat y =>
                        simp only [Option.some.injEq] at hres
                        obtain ⟨rfl, -⟩ := hres
                        exact Nat.zero_le _
            | «repeat» count step init =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, a₂, hs, a₃, hi, hloop⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vs, ⟨b₂, hb₂⟩⟩ := a₂
                obtain ⟨vi, ⟨b₃, hb₃⟩⟩ := a₃
                dsimp only at hc hs hi hb₁ hb₂ hb₃ hloop
                cases vc with
                | nat k =>
                    cases vs with
                    | closure env' body =>
                        simp only [Option.map_eq_some_iff] at hloop
                        obtain ⟨x, hx, hxr⟩ := hloop
                        have henv' : env'.deepMagnitude ≤ cap :=
                          ihEval cap b₁ (by omega) step env henv hs
                        have hvi : vi.deepMagnitude ≤ cap :=
                          ihEval cap b₂ (by omega) init env henv hi
                        have hx' := ihLoop cap b₃ (by omega) body
                          env' henv' k hvi hx
                        have hv : v = x.1 :=
                          (congrArg Prod.fst hxr).symm
                        rw [hv]; exact hx'
      · intro cap m hm Γ τ body env henv k v w r hv h
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            have hw : w = x := (congrArg Prod.fst hxr).symm
            rw [hw]; exact hv
        | succ k =>
            cases m with
            | zero => simp [loopBounded] at h
            | succ m =>
                have hm' : m ≤ n := by omega
                simp only [loopBounded, Option.bind_eq_some_iff] at h
                obtain ⟨x, hx, a₁, hbody, hloop⟩ := h
                obtain ⟨v', ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hloop
                simp only [Option.map_eq_some_iff] at hloop
                obtain ⟨y, hy, hyr⟩ := hloop
                have hcons : (VEnv.cons v env).deepMagnitude
                    ≤ cap := by
                  simp only [VEnv.deepMagnitude]
                  exact Nat.max_le.mpr ⟨hv, henv⟩
                have hv' : v'.deepMagnitude ≤ cap :=
                  ihEval cap m hm' body (.cons v env) hcons hbody
                have hy' := ihLoop cap b₁ (by omega) body env
                  henv k hv' hy
                have hw : w = y.1 := (congrArg Prod.fst hyr).symm
                rw [hw]; exact hy'

/-- Deep-magnitude invariant of bounded evaluation: starting
from an environment whose deep magnitude is within `cap`,
every produced value — closures included, through everything
they capture — has deep magnitude within `cap`.  The `lam`
case needs no extra check: the captured environment is
already within `cap` by the invariant. -/
theorem evalBounded_deepMagnitude_le {cap b : Nat}
    {Γ : List Ty} {τ : Ty} {e : Expr Γ τ} {env : VEnv Γ}
    (henv : env.deepMagnitude ≤ cap)
    {v : Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalBounded cap b e env = some (v, r)) :
    v.deepMagnitude ≤ cap :=
  (evalBounded_loopBounded_deep_le b).1 cap b (Nat.le_refl b)
    e env henv h

/-- Deep-magnitude invariant of the bounded loop. -/
theorem loopBounded_deepMagnitude_le {cap b : Nat}
    {Γ : List Ty} {τ : Ty} {body : Expr (τ :: Γ) τ}
    {env : VEnv Γ} (henv : env.deepMagnitude ≤ cap)
    {k : Nat} {v w : Value τ} {r : {r : Nat // r ≤ b}}
    (hv : v.deepMagnitude ≤ cap)
    (h : loopBounded cap body env k b v = some (w, r)) :
    w.deepMagnitude ≤ cap :=
  (evalBounded_loopBounded_deep_le b).2 cap b (Nat.le_refl b)
    body env henv k hv h

/-- A closed bounded run's returned value always has deep
magnitude within `cap` (the initial environment is empty):
the deep output check of `runClosedStepsBoundedDeep` never
refuses a value a closed bounded run produced.  It remains
the right gate for closures supplied from outside a run. -/
theorem runClosedStepsBounded_deepMagnitude_le
    {maxWeight budget cap : Nat} {τ : Ty} {r : Raw}
    {v : Value τ}
    (h : runClosedStepsBounded maxWeight budget cap τ r =
      some v) :
    v.deepMagnitude ≤ cap := by
  unfold runClosedStepsBounded at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨e, -, x, hx, hxr⟩ := h
  have hv : v = x.1 := hxr.symm
  rw [hv]
  exact evalBounded_deepMagnitude_le (Nat.zero_le cap) hx

/-- Hence the deep-bounded and plain bounded closed entry
points agree exactly: for closed programs the deep output
check is redundant (proved, not assumed).  For values
crossing in from outside, `checkDeepMagnitude` is still the
gate that sees captured environments. -/
theorem runClosedStepsBoundedDeep_eq_runClosedStepsBounded
    (maxWeight budget cap : Nat) (τ : Ty) (r : Raw) :
    runClosedStepsBoundedDeep maxWeight budget cap τ r =
      runClosedStepsBounded maxWeight budget cap τ r := by
  unfold runClosedStepsBoundedDeep
  cases h : runClosedStepsBounded maxWeight budget cap τ r with
  | none => rfl
  | some v =>
      simp only [Option.bind_some]
      exact checkDeepMagnitude_eq_some_iff.mpr
        ⟨rfl, runClosedStepsBounded_deepMagnitude_le h⟩


end AxiomLang

#print axioms AxiomLang.magnitude_le_deepMagnitude
#print axioms AxiomLang.lookupV_deepMagnitude_le
#print axioms AxiomLang.closure_captured_magnitude_le
#print axioms AxiomLang.checkDeepMagnitude_eq_some_iff
#print axioms AxiomLang.checkMagnitude_of_checkDeepMagnitude
#print axioms AxiomLang.shallow_check_passes_capturing_closure
#print axioms AxiomLang.runClosedStepsBoundedDeep_eq_some_iff
#print axioms AxiomLang.runClosedStepsBoundedDeep_mono

#print axioms AxiomLang.evalBounded_deepMagnitude_le
#print axioms AxiomLang.loopBounded_deepMagnitude_le
#print axioms AxiomLang.runClosedStepsBounded_deepMagnitude_le
#print axioms AxiomLang.runClosedStepsBoundedDeep_eq_runClosedStepsBounded
