import AxiomLang.DeepSize
import AxiomProofs.DeepMagnitude

/-!
# Deep size: proofs

- Every value has deep size at least `1`; environment length is
  at most deep size; lookup never finds a value larger than its
  environment.
- `checkDeepSize` succeeds exactly when the deep size is within
  `sizeCap`, and is monotone in `sizeCap`.
- Counterexample: a closure capturing three zeroes passes the
  deep-magnitude check at `cap = 0` and is refused by the size
  check at `sizeCap = 2` — magnitude and size are independent
  gates, and neither implies the other.
- The growth invariant of `evalBounded`/`loopBounded`: a
  produced value's deep size is at most
  `3 ^ (budget - remaining) * (env.deepSize + 1)` (for the loop,
  `env.deepSize + accumulator.deepSize + 1`).  Deep size can
  therefore grow at most exponentially in the steps actually
  consumed; the factor `3` is the closed form the induction
  closes under (one application combines two values grown from
  the same environment), not a tight bound.
- A closed bounded run's returned value has deep size at most
  `3 ^ budget`, so `runClosedStepsBoundedSized` with
  `sizeCap ≥ 3 ^ budget` agrees exactly with
  `runClosedStepsBoundedDeep` on closed programs.  The size
  check remains the gate for closures supplied from outside a
  run, whose captured environment was never checked, and for
  gate configurations that want a smaller explicit size cap
  than the budget alone implies.

Not claimed: a byte-size, VM-heap, or wall-clock bound.  Deep
size counts value nodes; a nat/int node's magnitude is bounded
separately by `cap`, and closure bodies are code bounded by
the gate's weight check.
-/

namespace AxiomLang

/-- Every value occupies at least one node. -/
theorem deepSize_pos {τ : Ty} (v : Value τ) :
    1 ≤ v.deepSize := by
  cases v <;> simp [Value.deepSize]

/-- Lookup never finds a value larger than its environment. -/
theorem lookupV_deepSize_le {Γ : List Ty} {τ : Ty}
    (x : Var Γ τ) (env : VEnv Γ) :
    (x.lookupV env).deepSize ≤ env.deepSize := by
  induction x with
  | zero =>
      cases env with
      | cons v env =>
          simp only [Var.lookupV, VEnv.deepSize]
          omega
  | succ x ih =>
      cases env with
      | cons v env =>
          refine Nat.le_trans (ih env) ?_
          simp only [VEnv.deepSize]
          omega

/-- Environment length is at most deep size: bounding deep
size bounds how many entries a captured environment carries. -/
theorem length_le_deepSize {Γ : List Ty} (env : VEnv Γ) :
    env.length ≤ env.deepSize := by
  induction Γ with
  | nil =>
      cases env
      exact Nat.le_refl 0
  | cons τ Γ ih =>
      cases env with
      | cons v env =>
          simp only [VEnv.length, VEnv.deepSize]
          have h1 := deepSize_pos v
          have h2 := ih env
          omega

/-- The size check succeeds exactly on the value itself when
its deep size is within `sizeCap`. -/
theorem checkDeepSize_eq_some_iff {τ : Ty} {sizeCap : Nat}
    {v w : Value τ} :
    checkDeepSize sizeCap v = some w ↔
      w = v ∧ v.deepSize ≤ sizeCap := by
  unfold checkDeepSize
  by_cases h : v.deepSize ≤ sizeCap <;> simp [h, eq_comm]

/-- The size check refuses exactly when the deep size exceeds
`sizeCap`. -/
theorem checkDeepSize_eq_none_iff {τ : Ty} {sizeCap : Nat}
    {v : Value τ} :
    checkDeepSize sizeCap v = none ↔ sizeCap < v.deepSize := by
  unfold checkDeepSize
  by_cases h : v.deepSize ≤ sizeCap
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

/-- The size check is monotone in `sizeCap`. -/
theorem checkDeepSize_mono {τ : Ty} {sizeCap sizeCap' : Nat}
    (hcap : sizeCap ≤ sizeCap') {v : Value τ}
    (h : checkDeepSize sizeCap v = some v) :
    checkDeepSize sizeCap' v = some v := by
  rw [checkDeepSize_eq_some_iff] at h ⊢
  exact ⟨h.1, Nat.le_trans h.2 hcap⟩

/-- Magnitude and size are independent gates: a closure
capturing three zeroes passes the deep-magnitude check at
`cap = 0` (nothing it captures is large) and is refused by
the size check at `sizeCap = 2` (it carries four nodes). -/
theorem magnitude_check_passes_wide_closure :
    checkDeepMagnitude 0
        (.closure
          (.cons (.nat 0) (.cons (.nat 0)
            (.cons (.nat 0) .nil)))
          (.var .zero) :
          Value (.arrow .nat .nat)) =
      some (.closure
          (.cons (.nat 0) (.cons (.nat 0)
            (.cons (.nat 0) .nil)))
          (.var .zero)) ∧
    checkDeepSize 2
        (.closure
          (.cons (.nat 0) (.cons (.nat 0)
            (.cons (.nat 0) .nil)))
          (.var .zero) :
          Value (.arrow .nat .nat)) = none := by
  constructor <;> rfl

/-- Sized entry success is deep entry success with the same
value plus the size bound on the returned value. -/
theorem runClosedStepsBoundedSized_eq_some_iff
    {maxWeight budget cap sizeCap : Nat} {τ : Ty} {r : Raw}
    {v : Value τ} :
    runClosedStepsBoundedSized maxWeight budget cap sizeCap τ r =
        some v ↔
      runClosedStepsBoundedDeep maxWeight budget cap τ r =
          some v ∧
        v.deepSize ≤ sizeCap := by
  unfold runClosedStepsBoundedSized
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, hsize⟩ := h
    obtain ⟨rfl, hle⟩ := checkDeepSize_eq_some_iff.mp hsize
    exact ⟨hw, hle⟩
  · intro h
    obtain ⟨hw, hle⟩ := h
    simp only [Option.bind_eq_some_iff]
    exact ⟨v, hw, checkDeepSize_eq_some_iff.mpr ⟨rfl, hle⟩⟩

/-- The sized entry point is monotone in `sizeCap`. -/
theorem runClosedStepsBoundedSized_mono
    {maxWeight budget cap sizeCap sizeCap' : Nat}
    (hcap : sizeCap ≤ sizeCap') {τ : Ty} {r : Raw}
    {v : Value τ}
    (h : runClosedStepsBoundedSized maxWeight budget cap sizeCap
      τ r = some v) :
    runClosedStepsBoundedSized maxWeight budget cap sizeCap'
      τ r = some v := by
  have h' := runClosedStepsBoundedSized_eq_some_iff.mp h
  apply runClosedStepsBoundedSized_eq_some_iff.mpr
  exact ⟨h'.1, Nat.le_trans h'.2 hcap⟩

/-- Combining two values grown from the same base: if each is
within a power-of-three multiple of `T`, their sum is within
the next power.  This is the step that fixes the factor `3`
in the growth invariant. -/
private theorem pow3_add_le (a b : Nat) :
    3 ^ a + 3 ^ b ≤ 3 ^ (a + b + 1) := by
  have h1 : 3 ^ a ≤ 3 ^ (a + b) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 ^ b ≤ 3 ^ (a + b) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 3 ^ (a + b + 1) = 3 * 3 ^ (a + b) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

private theorem size_add_le {u w a b T : Nat}
    (hu : u ≤ 3 ^ a * T) (hw : w ≤ 3 ^ b * T) :
    u + w ≤ 3 ^ (a + b + 1) * T := by
  calc u + w ≤ 3 ^ a * T + 3 ^ b * T := Nat.add_le_add hu hw
    _ = (3 ^ a + 3 ^ b) * T := (Nat.add_mul _ _ _).symm
    _ ≤ 3 ^ (a + b + 1) * T :=
        Nat.mul_le_mul_right T (pow3_add_le a b)

private theorem size_trans {x S T a b : Nat}
    (hx : x ≤ 3 ^ a * S) (hS : S ≤ 3 ^ b * T) :
    x ≤ 3 ^ (a + b) * T := by
  calc x ≤ 3 ^ a * S := hx
    _ ≤ 3 ^ a * (3 ^ b * T) := Nat.mul_le_mul_left _ hS
    _ = 3 ^ (a + b) * T := by rw [Nat.pow_add, Nat.mul_assoc]

/-- Deep-size growth invariant, evaluator and loop together,
for every budget up to the induction bound: a produced value's
deep size is at most `3 ^ (budget - remaining)` times one plus
the deep size it started from (the environment's, plus the
accumulator's for the loop).  Counting consumed steps, not
granted budget, is what makes the induction close: an
application's body runs in an environment assembled from two
values that were each already grown, and only the steps they
consumed pay for that growth. -/
private theorem evalBounded_loopBounded_size_le : ∀ (b : Nat),
    (∀ (cap m : Nat), m ≤ b →
      ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ),
      ∀ {v : Value τ} {r : {r : Nat // r ≤ m}},
      evalBounded cap m e env = some (v, r) →
      v.deepSize ≤ 3 ^ (m - r.1) * (env.deepSize + 1)) ∧
    (∀ (cap m : Nat), m ≤ b →
      ∀ {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
      (env : VEnv Γ) (k : Nat) {v w : Value τ}
      {r : {r : Nat // r ≤ m}},
      loopBounded cap body env k m v = some (w, r) →
      w.deepSize ≤
        3 ^ (m - r.1) * (env.deepSize + v.deepSize + 1)) := by
  intro b
  induction b with
  | zero =>
      constructor
      · intro cap m hm Γ τ e env v r h
        obtain rfl : m = 0 := by omega
        cases e <;> simp [evalBounded] at h
      · intro cap m hm Γ τ body env k v w r h
        obtain rfl : m = 0 := by omega
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            have hw : w = x := (congrArg Prod.fst hxr).symm
            have hr : r.1 = 0 :=
              (congrArg (fun p => p.2.1) hxr).symm
            rw [hw, hr]
            simp
            omega
        | succ k => simp [loopBounded] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro cap m hm Γ τ e env v r h
        cases m with
        | zero => cases e <;> simp [evalBounded] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            cases e with
            | litNat k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                have hv : v = .nat k := (congrArg Prod.fst hxr).symm
                have hr : r.1 = m :=
                  (congrArg (fun p => p.2.1) hxr).symm
                rw [hv, hr]
                simp [Value.deepSize]
                omega
            | litInt k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                have hv : v = .int k := (congrArg Prod.fst hxr).symm
                have hr : r.1 = m :=
                  (congrArg (fun p => p.2.1) hxr).symm
                rw [hv, hr]
                simp [Value.deepSize]
                omega
            | litBool k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                have hv : v = .bool k :=
                  (congrArg Prod.fst hxr).symm
                have hr : r.1 = m :=
                  (congrArg (fun p => p.2.1) hxr).symm
                rw [hv, hr]
                simp [Value.deepSize]
                omega
            | var x =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨y, hy, hyr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hy
                have hv : v = x.lookupV env :=
                  (congrArg Prod.fst hyr).symm
                have hr : r.1 = m :=
                  (congrArg (fun p => p.2.1) hyr).symm
                rw [hv, hr]
                have hle := lookupV_deepSize_le x env
                simp
                omega
            | lam body =>
                simp only [evalBounded] at h
                have hv : v = .closure env body :=
                  (congrArg Prod.fst (Option.some.inj h)).symm
                have hr : r.1 = m :=
                  (congrArg (fun p => p.2.1)
                    (Option.some.inj h)).symm
                rw [hv, hr]
                have hsize : (Value.closure env body).deepSize =
                    1 + env.deepSize := rfl
                rw [hsize]
                simp
                omega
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
                    have hv : v = x.1 :=
                      (congrArg Prod.fst hxr).symm
                    have hr : r.1 = x.2.1 :=
                      (congrArg (fun p => p.2.1) hxr).symm
                    have hf' := ihEval cap m hm' f env hf
                    have ha' := ihEval cap b₁ (by omega) a env ha
                    have hx' := ihEval cap b₂ (by omega) body
                      (.cons va env') hx
                    simp only [Value.deepSize] at hf'
                    simp only [VEnv.deepSize] at hx'
                    have hcomb : va.deepSize + env'.deepSize + 1 ≤
                        3 ^ (m - b₂ + 1) * (env.deepSize + 1) := by
                      have hsum := size_add_le ha' hf'
                      have hexp : (b₁ - b₂) + (m - b₁) + 1 =
                          m - b₂ + 1 := by omega
                      rw [hexp] at hsum
                      omega
                    have hfin := size_trans hx' hcomb
                    have hexp : (b₂ - x.2.1) + (m - b₂ + 1) =
                        m + 1 - r.1 := by
                      have := x.2.2; omega
                    rw [hexp] at hfin
                    rw [hv]
                    exact hfin
            | ite c t e =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                cases vc with
                | bool cond =>
                    cases cond with
                    | true =>
                        simp only [Option.map_eq_some_iff]
                          at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        have hx' := ihEval cap b₁ (by omega) t env
                          hx
                        have hv : v = x.1 :=
                          (congrArg Prod.fst hxr).symm
                        have hr : r.1 = x.2.1 :=
                          (congrArg (fun p => p.2.1) hxr).symm
                        rw [hv]
                        refine Nat.le_trans hx' ?_
                        apply Nat.mul_le_mul_right
                        apply Nat.pow_le_pow_right (by omega)
                        have := x.2.2; omega
                    | false =>
                        simp only [Option.map_eq_some_iff]
                          at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        have hx' := ihEval cap b₁ (by omega) e env
                          hx
                        have hv : v = x.1 :=
                          (congrArg Prod.fst hxr).symm
                        have hr : r.1 = x.2.1 :=
                          (congrArg (fun p => p.2.1) hxr).symm
                        rw [hv]
                        refine Nat.le_trans hx' ?_
                        apply Nat.mul_le_mul_right
                        apply Nat.pow_le_pow_right (by omega)
                        have := x.2.2; omega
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
                        obtain ⟨rfl, -⟩ := checkMagnitude_some hw
                        have hv : v = .int (x + y) :=
                          (congrArg Prod.fst hwr).symm
                        have hr : r.1 = b₂ :=
                          (congrArg (fun p => p.2.1) hwr).symm
                        rw [hv, hr]
                        simp only [Value.deepSize]
                        have hpow : 1 ≤ 3 ^ (m + 1 - b₂) :=
                          Nat.one_le_pow _ _ (by omega)
                        exact Nat.le_trans hpow (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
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
                        obtain ⟨rfl, -⟩ := checkMagnitude_some hw
                        have hv : v = .int (x - y) :=
                          (congrArg Prod.fst hwr).symm
                        have hr : r.1 = b₂ :=
                          (congrArg (fun p => p.2.1) hwr).symm
                        rw [hv, hr]
                        simp only [Value.deepSize]
                        have hpow : 1 ≤ 3 ^ (m + 1 - b₂) :=
                          Nat.one_le_pow _ _ (by omega)
                        exact Nat.le_trans hpow (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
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
                        obtain ⟨rfl, -⟩ := checkMagnitude_some hw
                        have hv : v = .int (x * y) :=
                          (congrArg Prod.fst hwr).symm
                        have hr : r.1 = b₂ :=
                          (congrArg (fun p => p.2.1) hwr).symm
                        rw [hv, hr]
                        simp only [Value.deepSize]
                        have hpow : 1 ≤ 3 ^ (m + 1 - b₂) :=
                          Nat.one_le_pow _ _ (by omega)
                        exact Nat.le_trans hpow (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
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
                        simp only [Value.deepSize]
                        have hpow : 1 ≤ 3 ^ (m + 1 - b₂) :=
                          Nat.one_le_pow _ _ (by omega)
                        exact Nat.le_trans hpow (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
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
                        simp only [Value.deepSize]
                        have hpow : 1 ≤ 3 ^ (m + 1 - b₂) :=
                          Nat.one_le_pow _ _ (by omega)
                        exact Nat.le_trans hpow (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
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
                        have hv : v = x.1 :=
                          (congrArg Prod.fst hxr).symm
                        have hr : r.1 = x.2.1 :=
                          (congrArg (fun p => p.2.1) hxr).symm
                        have hs' := ihEval cap b₁ (by omega) step
                          env hs
                        have hi' := ihEval cap b₂ (by omega) init
                          env hi
                        have hx' := ihLoop cap b₃ (by omega) body
                          env' k hx
                        simp only [Value.deepSize] at hs'
                        have hcomb : env'.deepSize + vi.deepSize + 1 ≤
                            3 ^ (b₁ - b₃ + 1) *
                              (env.deepSize + 1) := by
                          have hsum := size_add_le hi' hs'
                          have hexp : (b₂ - b₃) + (b₁ - b₂) + 1 =
                              b₁ - b₃ + 1 := by omega
                          rw [hexp] at hsum
                          omega
                        have hfin := size_trans hx' hcomb
                        have hexp : (b₃ - x.2.1) + (b₁ - b₃ + 1) ≤
                            m + 1 - r.1 := by
                          have := x.2.2; omega
                        rw [hv]
                        refine Nat.le_trans hfin ?_
                        apply Nat.mul_le_mul_right
                        exact Nat.pow_le_pow_right (by omega)
                          hexp
      · intro cap m hm Γ τ body env k v w r h
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            have hw : w = x := (congrArg Prod.fst hxr).symm
            have hr : r.1 = m :=
              (congrArg (fun p => p.2.1) hxr).symm
            rw [hw, hr]
            simp
            omega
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
                have hw : w = y.1 := (congrArg Prod.fst hyr).symm
                have hr : r.1 = y.2.1 :=
                  (congrArg (fun p => p.2.1) hyr).symm
                have hbody' := ihEval cap m hm' body
                  (.cons v env) hbody
                have hy' := ihLoop cap b₁ (by omega) body env
                  k hy
                simp only [VEnv.deepSize] at hbody'
                rw [Nat.add_comm v.deepSize env.deepSize] at hbody'
                have hcomb : env.deepSize + v'.deepSize + 1 ≤
                    3 ^ (m - b₁ + 1) *
                      (env.deepSize + v.deepSize + 1) := by
                  have hS : env.deepSize + v.deepSize + 1 ≤
                      3 ^ (m - b₁) *
                        (env.deepSize + v.deepSize + 1) :=
                    Nat.le_mul_of_pos_left _
                      (Nat.pow_pos (a := 3) (n := m - b₁) (by omega))
                  have h3 : 3 ^ (m - b₁ + 1) *
                        (env.deepSize + v.deepSize + 1) =
                      3 * (3 ^ (m - b₁) *
                        (env.deepSize + v.deepSize + 1)) := by
                    rw [Nat.pow_succ, Nat.mul_comm (3 ^ (m - b₁)) 3,
                      Nat.mul_assoc]
                  rw [h3]
                  omega
                have hfin := size_trans hy' hcomb
                have hexp : (b₁ - y.2.1) + (m - b₁ + 1) =
                    m + 1 - r.1 := by
                  have := y.2.2; omega
                rw [hexp] at hfin
                rw [hw]
                exact hfin

/-- Deep-size growth invariant of bounded evaluation: the
produced value's deep size is at most
`3 ^ (budget - remaining) * (env.deepSize + 1)`.  In
particular a closure created at a `lam` node, and every value
assembled from captured environments along the way, carries
at most exponentially (in consumed steps) more environment
than the run started with. -/
theorem evalBounded_deepSize_le {cap b : Nat}
    {Γ : List Ty} {τ : Ty} {e : Expr Γ τ} {env : VEnv Γ}
    {v : Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalBounded cap b e env = some (v, r)) :
    v.deepSize ≤ 3 ^ (b - r.1) * (env.deepSize + 1) :=
  (evalBounded_loopBounded_size_le b).1 cap b (Nat.le_refl b)
    e env h

/-- Deep-size growth invariant of the bounded loop. -/
theorem loopBounded_deepSize_le {cap b : Nat}
    {Γ : List Ty} {τ : Ty} {body : Expr (τ :: Γ) τ}
    {env : VEnv Γ} {k : Nat} {v w : Value τ}
    {r : {r : Nat // r ≤ b}}
    (h : loopBounded cap body env k b v = some (w, r)) :
    w.deepSize ≤
      3 ^ (b - r.1) * (env.deepSize + v.deepSize + 1) :=
  (evalBounded_loopBounded_size_le b).2 cap b (Nat.le_refl b)
    body env k h

/-- A closed bounded run's returned value has deep size at
most `3 ^ budget` (the initial environment is empty). -/
theorem runClosedStepsBounded_deepSize_le
    {maxWeight budget cap : Nat} {τ : Ty} {r : Raw}
    {v : Value τ}
    (h : runClosedStepsBounded maxWeight budget cap τ r =
      some v) :
    v.deepSize ≤ 3 ^ budget := by
  unfold runClosedStepsBounded at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨e, -, x, hx, hxr⟩ := h
  have hv : v = x.1 := hxr.symm
  rw [hv]
  have hle := evalBounded_deepSize_le hx
  simp only [VEnv.deepSize] at hle
  refine Nat.le_trans hle ?_
  have hexp : budget - x.2.1 ≤ budget := by omega
  calc 3 ^ (budget - x.2.1) * (0 + 1)
      = 3 ^ (budget - x.2.1) := by simp
    _ ≤ 3 ^ budget :=
        Nat.pow_le_pow_right (by omega) hexp

/-- Hence, with `sizeCap ≥ 3 ^ budget`, the sized and deep
closed entry points agree exactly: the size check never
refuses a value a closed bounded run produced.  A smaller
`sizeCap` is a real extra gate, and `checkDeepSize` remains
the gate for closures supplied from outside a run. -/
theorem runClosedStepsBoundedSized_eq_deep_of_sizeCap_ge
    {maxWeight budget cap sizeCap : Nat}
    (hcap : 3 ^ budget ≤ sizeCap) (τ : Ty) (r : Raw) :
    runClosedStepsBoundedSized maxWeight budget cap sizeCap τ r =
      runClosedStepsBoundedDeep maxWeight budget cap τ r := by
  unfold runClosedStepsBoundedSized
  cases h : runClosedStepsBoundedDeep maxWeight budget cap τ r with
  | none => rfl
  | some v =>
      simp only [Option.bind_some]
      apply checkDeepSize_eq_some_iff.mpr
      refine ⟨rfl, Nat.le_trans ?_ hcap⟩
      have hdeep := runClosedStepsBoundedDeep_eq_some_iff.mp h
      exact runClosedStepsBounded_deepSize_le hdeep.1

end AxiomLang

#print axioms AxiomLang.deepSize_pos
#print axioms AxiomLang.lookupV_deepSize_le
#print axioms AxiomLang.length_le_deepSize
#print axioms AxiomLang.checkDeepSize_eq_some_iff
#print axioms AxiomLang.checkDeepSize_eq_none_iff
#print axioms AxiomLang.magnitude_check_passes_wide_closure
#print axioms AxiomLang.runClosedStepsBoundedSized_eq_some_iff
#print axioms AxiomLang.runClosedStepsBoundedSized_mono
#print axioms AxiomLang.evalBounded_deepSize_le
#print axioms AxiomLang.loopBounded_deepSize_le
#print axioms AxiomLang.runClosedStepsBounded_deepSize_le
#print axioms AxiomLang.runClosedStepsBoundedSized_eq_deep_of_sizeCap_ge
