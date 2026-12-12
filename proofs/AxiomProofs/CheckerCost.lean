import AxiomLang.CheckerCost
import AxiomProofs.Completeness
import AxiomProofs.Entry

/-!
# Checker complexity budget: proofs

`inferCounted` returns exactly what `infer` returns
(`inferCounted_fst`), and its step count is bounded by
`20 * r.size * checkerCostFactor Γ r`
(`inferCounted_cost_le`).  For a closed submission the context terms
vanish, giving `O(size * weight)`, hence `O(weight^2)` since
`size ≤ weight` (`Raw.size_le_weight`).

This is a bound on the checker's own traversal steps under the
charging scheme documented in `src/AxiomLang/CheckerCost.lean`.  It
is not a wall-clock or heap bound and not a lower bound; no
optimality claim is made.
-/

namespace AxiomLang

theorem lookupCounted_fst : ∀ (Γ : List Ty) (i : Nat),
    (lookupCounted Γ i).1 = lookupVar Γ i := by
  intro Γ
  induction Γ with
  | nil => intro i; rfl
  | cons τ Γ ih =>
      intro i
      cases i with
      | zero => rfl
      | succ i =>
          simp only [lookupCounted, lookupVar, ← ih i]

theorem lookupCounted_cost_le : ∀ (Γ : List Ty) (i : Nat),
    (lookupCounted Γ i).2 ≤ Γ.length + 1 := by
  intro Γ
  induction Γ with
  | nil => intro i; simp [lookupCounted]
  | cons τ Γ ih =>
      intro i
      cases i with
      | zero => simp [lookupCounted]
      | succ i =>
          simp only [lookupCounted, List.length_cons]
          cases h : lookupCounted Γ i with
          | mk o c =>
              simp only []
              have := ih i
              rw [h] at this
              simp only [] at this
              omega

theorem expectCounted_fst {Γ : List Ty} (τ : Ty)
    (o : Option (Σ σ, Expr Γ σ)) :
    (expectCounted τ o).1 = expect τ o := by
  cases o with
  | none => rfl
  | some p =>
      obtain ⟨σ, e⟩ := p
      rfl

theorem expectCounted_cost_le {Γ : List Ty} (τ : Ty)
    (o : Option (Σ σ, Expr Γ σ)) :
    (expectCounted τ o).2 ≤
      τ.size + (match o with | some ⟨σ, _⟩ => σ.size | none => 0) := by
  cases o with
  | none => simp [expectCounted]
  | some p =>
      obtain ⟨σ, e⟩ := p
      simp [expectCounted]

/-- A type occurring in a context is no larger than the context
weight. -/
theorem ctxWeight_of_getElem? : ∀ (Γ : List Ty) (i : Nat) (τ : Ty),
    Γ[i]? = some τ → τ.size ≤ ctxWeight Γ := by
  intro Γ
  induction Γ with
  | nil => intro i τ h; simp at h
  | cons σ Γ ih =>
      intro i τ h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp [ctxWeight]
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          have := ih i τ h
          simp [ctxWeight]
          omega

/-- The type the checker assigns is at most twice the submission
weight plus the context weight and node count: annotations are the
only source of large types, and each arrow the checker builds
re-charges its domain annotation once. -/
theorem hasType_type_size_le {Γ : List Ty} {r : Raw} {τ : Ty}
    (h : HasType Γ r τ) :
    τ.size ≤ 2 * r.weight + ctxWeight Γ + r.size := by
  induction h with
  | litNat n => simp [Raw.weight, Raw.size, Ty.size]
  | litInt n => simp [Raw.weight, Raw.size, Ty.size]
  | litBool b => simp [Raw.weight, Raw.size, Ty.size]
  | var hget =>
      have := ctxWeight_of_getElem? _ _ _ hget
      simp [Raw.weight, Raw.size]
      omega
  | lam _ ih =>
      simp only [Raw.weight, Raw.size, Ty.size, ctxWeight] at *
      omega
  | app _ _ ihf _ =>
      simp only [Raw.weight, Raw.size, Ty.size] at *
      omega
  | ite _ _ _ _ iht _ =>
      simp only [Raw.weight, Raw.size] at *
      omega
  | add _ _ _ _ => simp [Raw.weight, Raw.size, Ty.size]; omega
  | sub _ _ _ _ => simp [Raw.weight, Raw.size, Ty.size]; omega
  | mul _ _ _ _ => simp [Raw.weight, Raw.size, Ty.size]; omega
  | lt _ _ _ _ => simp [Raw.weight, Raw.size, Ty.size]; omega
  | eqNat _ _ _ _ => simp [Raw.weight, Raw.size, Ty.size]; omega
  | «repeat» _ _ _ _ _ ihi =>
      simp only [Raw.weight, Raw.size] at *
      omega

theorem infer_type_size_le {Γ : List Ty} {r : Raw} {τ : Ty}
    {e : Expr Γ τ} (h : infer Γ r = some ⟨τ, e⟩) :
    τ.size ≤ 2 * r.weight + ctxWeight Γ + r.size :=
  hasType_type_size_le (infer_hasType r Γ τ e h)

theorem inferCounted_fst : ∀ (r : Raw) (Γ : List Ty),
    (inferCounted Γ r).1 = infer Γ r := by
  intro r
  induction r with
  | litNat n => intro Γ; rfl
  | litInt n => intro Γ; rfl
  | litBool b => intro Γ; rfl
  | var i =>
      intro Γ
      simp only [inferCounted, infer, lookupCounted_fst]
  | lam dom body ih =>
      intro Γ
      simp only [inferCounted, infer, ← ih (dom :: Γ)]
  | app f a ihf iha =>
      intro Γ
      simp only [inferCounted, infer, ← ihf Γ, ← iha Γ]
      cases hf : (inferCounted Γ f).1 with
      | none => rfl
      | some p =>
          obtain ⟨τf, f'⟩ := p
          cases τf <;>
            simp [expectCounted_fst, Option.map_eq_bind, Function.comp_def]
  | ite c t e ihc iht ihe =>
      intro Γ
      simp only [inferCounted, infer, ← ihc Γ, ← iht Γ, ← ihe Γ,
        expectCounted_fst]
      cases hc : expect .bool (inferCounted Γ c).1 with
      | none => simp
      | some c' =>
          cases ht : (inferCounted Γ t).1 with
          | none => simp
          | some p =>
              obtain ⟨τ, t'⟩ := p
              simp [Option.map_eq_bind, Function.comp_def]
  | add a b iha ihb =>
      intro Γ
      simp only [inferCounted, infer, ← iha Γ, ← ihb Γ, expectCounted_fst]
      cases ha : expect .int (inferCounted Γ a).1 with
      | none => simp
      | some a' =>
          simp [Option.map_eq_bind, Function.comp_def]
  | sub a b iha ihb =>
      intro Γ
      simp only [inferCounted, infer, ← iha Γ, ← ihb Γ, expectCounted_fst]
      cases ha : expect .int (inferCounted Γ a).1 with
      | none => simp
      | some a' =>
          simp [Option.map_eq_bind, Function.comp_def]
  | mul a b iha ihb =>
      intro Γ
      simp only [inferCounted, infer, ← iha Γ, ← ihb Γ, expectCounted_fst]
      cases ha : expect .int (inferCounted Γ a).1 with
      | none => simp
      | some a' =>
          simp [Option.map_eq_bind, Function.comp_def]
  | lt a b iha ihb =>
      intro Γ
      simp only [inferCounted, infer, ← iha Γ, ← ihb Γ, expectCounted_fst]
      cases ha : expect .int (inferCounted Γ a).1 with
      | none => simp
      | some a' =>
          simp [Option.map_eq_bind, Function.comp_def]
  | eqNat a b iha ihb =>
      intro Γ
      simp only [inferCounted, infer, ← iha Γ, ← ihb Γ, expectCounted_fst]
      cases ha : expect .nat (inferCounted Γ a).1 with
      | none => simp
      | some a' =>
          simp [Option.map_eq_bind, Function.comp_def]
  | «repeat» count step init ihc ihs ihi =>
      intro Γ
      simp only [inferCounted, infer, ← ihc Γ, ← ihs Γ, ← ihi Γ,
        expectCounted_fst]
      cases hc : expect .nat (inferCounted Γ count).1 with
      | none => simp
      | some count' =>
          cases hi : (inferCounted Γ init).1 with
          | none => simp
          | some p =>
              obtain ⟨τ, init'⟩ := p
              simp [Option.map_eq_bind, Function.comp_def]

theorem inferCounted_type_size_le {Γ : List Ty} {r : Raw} {τ : Ty}
    {e : Expr Γ τ} (h : (inferCounted Γ r).1 = some ⟨τ, e⟩) :
    τ.size ≤ 2 * r.weight + ctxWeight Γ + r.size := by
  apply infer_type_size_le
  rw [← inferCounted_fst r Γ]
  exact h

theorem expectCounted_cost_le_of_inferCounted {Γ : List Ty} {r : Raw}
    (τ : Ty) :
    (expectCounted τ (inferCounted Γ r).1).2 ≤
      τ.size + (2 * r.weight + ctxWeight Γ + r.size) := by
  have h := expectCounted_cost_le τ (inferCounted Γ r).1
  cases h1 : (inferCounted Γ r).1 with
  | none => simp [h1] at h; omega
  | some p =>
      obtain ⟨σ, e⟩ := p
      simp [h1] at h
      have hσ := inferCounted_type_size_le h1
      omega

/-- Monotonicity of the per-node budget in the cost factor. -/
theorem budget_mono {c s F₁ F₂ : Nat} (h : c ≤ 20 * s * F₁)
    (hF : F₁ ≤ F₂) : c ≤ 20 * s * F₂ :=
  Nat.le_trans h (Nat.mul_le_mul_left _ hF)

theorem checkerCostFactor_sub_le {Γ : List Ty} {r : Raw} :
    ctxWeight Γ ≤ checkerCostFactor Γ r ∧
    r.weight ≤ checkerCostFactor Γ r ∧
    r.size ≤ checkerCostFactor Γ r ∧
    Γ.length ≤ checkerCostFactor Γ r ∧
    2 ≤ checkerCostFactor Γ r := by
  simp only [checkerCostFactor]
  omega


theorem budget_sum1 {s F : Nat} :
    20 * s * F + 20 * F = 20 * (s + 1) * F := by
  rw [← Nat.add_mul, show 20 * s + 20 = 20 * (s + 1) by omega]

theorem budget_sum2 {s t F : Nat} :
    20 * s * F + 20 * t * F + 20 * F = 20 * (s + t + 1) * F := by
  rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega

theorem budget_sum3 {s t u F : Nat} :
    20 * s * F + 20 * t * F + 20 * u * F + 20 * F =
      20 * (s + t + u + 1) * F := by
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega


theorem inferCounted_cost_le : ∀ (r : Raw) (Γ : List Ty),
    (inferCounted Γ r).2 ≤ 20 * r.size * checkerCostFactor Γ r := by
  intro r
  induction r with
  | litNat n =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .litNat n)
      simp only [inferCounted, Raw.size]
      omega
  | litInt n =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .litInt n)
      simp only [inferCounted, Raw.size]
      omega
  | litBool b =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .litBool b)
      simp only [inferCounted, Raw.size]
      omega
  | var i =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .var i)
      have hl := lookupCounted_cost_le Γ i
      simp only [inferCounted, Raw.size]
      omega
  | lam dom body ih =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .lam dom body)
      have hFb : checkerCostFactor (dom :: Γ) body ≤
          checkerCostFactor Γ (.lam dom body) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size, ctxWeight,
          List.length_cons]; omega
      have hb := budget_mono (ih (dom :: Γ)) hFb
      have hsum : 20 * body.size * checkerCostFactor Γ (.lam dom body) +
            20 * checkerCostFactor Γ (.lam dom body) =
          20 * (Raw.lam dom body).size * checkerCostFactor Γ (.lam dom body) := budget_sum1
      simp only [inferCounted]
      omega
  | app f a ihf iha =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .app f a)
      have hsub : f.weight ≤ checkerCostFactor Γ (.app f a) ∧
          a.weight ≤ checkerCostFactor Γ (.app f a) ∧
          f.size ≤ checkerCostFactor Γ (.app f a) ∧
          a.size ≤ checkerCostFactor Γ (.app f a) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFf : checkerCostFactor Γ f ≤ checkerCostFactor Γ (.app f a) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFa : checkerCostFactor Γ a ≤ checkerCostFactor Γ (.app f a) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hf := budget_mono (ihf Γ) hFf
      have ha := budget_mono (iha Γ) hFa
      have hsum : 20 * f.size * checkerCostFactor Γ (.app f a) +
            20 * a.size * checkerCostFactor Γ (.app f a) +
            20 * checkerCostFactor Γ (.app f a) =
          20 * (Raw.app f a).size * checkerCostFactor Γ (.app f a) := budget_sum2
      simp only [inferCounted]
      cases hcase : (inferCounted Γ f).1 with
      | none => dsimp only; omega
      | some p =>
          obtain ⟨τf, f'⟩ := p
          cases τf with
          | nat => dsimp only; omega
          | int => dsimp only; omega
          | bool => dsimp only; omega
          | arrow σ τ =>
              have hσ : σ.size ≤ 2 * f.weight + ctxWeight Γ + f.size := by
                have h := inferCounted_type_size_le hcase
                simp only [Ty.size] at h
                omega
              have he := expectCounted_cost_le_of_inferCounted
                (Γ := Γ) (r := a) σ
              dsimp only; omega
  | ite c t e ihc iht ihe =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .ite c t e)
      have hsub : c.weight ≤ checkerCostFactor Γ (.ite c t e) ∧
          t.weight ≤ checkerCostFactor Γ (.ite c t e) ∧
          e.weight ≤ checkerCostFactor Γ (.ite c t e) ∧
          c.size ≤ checkerCostFactor Γ (.ite c t e) ∧
          t.size ≤ checkerCostFactor Γ (.ite c t e) ∧
          e.size ≤ checkerCostFactor Γ (.ite c t e) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFc : checkerCostFactor Γ c ≤ checkerCostFactor Γ (.ite c t e) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFt : checkerCostFactor Γ t ≤ checkerCostFactor Γ (.ite c t e) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFe : checkerCostFactor Γ e ≤ checkerCostFactor Γ (.ite c t e) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hc := budget_mono (ihc Γ) hFc
      have ht := budget_mono (iht Γ) hFt
      have he := budget_mono (ihe Γ) hFe
      have he1 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := c) .bool
      have hsum : 20 * c.size * checkerCostFactor Γ (.ite c t e) +
            20 * t.size * checkerCostFactor Γ (.ite c t e) +
            20 * e.size * checkerCostFactor Γ (.ite c t e) +
            20 * checkerCostFactor Γ (.ite c t e) =
          20 * (Raw.ite c t e).size * checkerCostFactor Γ (.ite c t e) := budget_sum3
      have hty : Ty.bool.size = 1 := rfl
      simp only [inferCounted]
      cases hcase : (expectCounted .bool (inferCounted Γ c).1).1 with
      | none => dsimp only; omega
      | some c' =>
          cases htcase : (inferCounted Γ t).1 with
          | none => dsimp only; omega
          | some p =>
              obtain ⟨τ, t'⟩ := p
              have hτ := inferCounted_type_size_le htcase
              have he2 := expectCounted_cost_le_of_inferCounted
                (Γ := Γ) (r := e) τ
              dsimp only; omega
  | add a b iha ihb =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .add a b)
      have hsub : a.weight ≤ checkerCostFactor Γ (.add a b) ∧
          b.weight ≤ checkerCostFactor Γ (.add a b) ∧
          a.size ≤ checkerCostFactor Γ (.add a b) ∧
          b.size ≤ checkerCostFactor Γ (.add a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFa : checkerCostFactor Γ a ≤
          checkerCostFactor Γ (.add a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFb : checkerCostFactor Γ b ≤
          checkerCostFactor Γ (.add a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have ha := budget_mono (iha Γ) hFa
      have hb := budget_mono (ihb Γ) hFb
      have he1 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := a) .int
      have he2 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := b) .int
      have hsum : 20 * a.size * checkerCostFactor Γ (.add a b) +
            20 * b.size * checkerCostFactor Γ (.add a b) +
            20 * checkerCostFactor Γ (.add a b) =
          20 * (Raw.add a b).size * checkerCostFactor Γ (.add a b) := budget_sum2
      have hty : Ty.int.size = 1 := rfl
      simp only [inferCounted]
      cases hcase : (expectCounted .int (inferCounted Γ a).1).1 with
      | none => dsimp only; omega
      | some a' => dsimp only; omega
  | sub a b iha ihb =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .sub a b)
      have hsub : a.weight ≤ checkerCostFactor Γ (.sub a b) ∧
          b.weight ≤ checkerCostFactor Γ (.sub a b) ∧
          a.size ≤ checkerCostFactor Γ (.sub a b) ∧
          b.size ≤ checkerCostFactor Γ (.sub a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFa : checkerCostFactor Γ a ≤
          checkerCostFactor Γ (.sub a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFb : checkerCostFactor Γ b ≤
          checkerCostFactor Γ (.sub a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have ha := budget_mono (iha Γ) hFa
      have hb := budget_mono (ihb Γ) hFb
      have he1 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := a) .int
      have he2 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := b) .int
      have hsum : 20 * a.size * checkerCostFactor Γ (.sub a b) +
            20 * b.size * checkerCostFactor Γ (.sub a b) +
            20 * checkerCostFactor Γ (.sub a b) =
          20 * (Raw.sub a b).size * checkerCostFactor Γ (.sub a b) := budget_sum2
      have hty : Ty.int.size = 1 := rfl
      simp only [inferCounted]
      cases hcase : (expectCounted .int (inferCounted Γ a).1).1 with
      | none => dsimp only; omega
      | some a' => dsimp only; omega
  | mul a b iha ihb =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .mul a b)
      have hsub : a.weight ≤ checkerCostFactor Γ (.mul a b) ∧
          b.weight ≤ checkerCostFactor Γ (.mul a b) ∧
          a.size ≤ checkerCostFactor Γ (.mul a b) ∧
          b.size ≤ checkerCostFactor Γ (.mul a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFa : checkerCostFactor Γ a ≤
          checkerCostFactor Γ (.mul a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFb : checkerCostFactor Γ b ≤
          checkerCostFactor Γ (.mul a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have ha := budget_mono (iha Γ) hFa
      have hb := budget_mono (ihb Γ) hFb
      have he1 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := a) .int
      have he2 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := b) .int
      have hsum : 20 * a.size * checkerCostFactor Γ (.mul a b) +
            20 * b.size * checkerCostFactor Γ (.mul a b) +
            20 * checkerCostFactor Γ (.mul a b) =
          20 * (Raw.mul a b).size * checkerCostFactor Γ (.mul a b) := budget_sum2
      have hty : Ty.int.size = 1 := rfl
      simp only [inferCounted]
      cases hcase : (expectCounted .int (inferCounted Γ a).1).1 with
      | none => dsimp only; omega
      | some a' => dsimp only; omega
  | lt a b iha ihb =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .lt a b)
      have hsub : a.weight ≤ checkerCostFactor Γ (.lt a b) ∧
          b.weight ≤ checkerCostFactor Γ (.lt a b) ∧
          a.size ≤ checkerCostFactor Γ (.lt a b) ∧
          b.size ≤ checkerCostFactor Γ (.lt a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFa : checkerCostFactor Γ a ≤
          checkerCostFactor Γ (.lt a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFb : checkerCostFactor Γ b ≤
          checkerCostFactor Γ (.lt a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have ha := budget_mono (iha Γ) hFa
      have hb := budget_mono (ihb Γ) hFb
      have he1 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := a) .int
      have he2 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := b) .int
      have hsum : 20 * a.size * checkerCostFactor Γ (.lt a b) +
            20 * b.size * checkerCostFactor Γ (.lt a b) +
            20 * checkerCostFactor Γ (.lt a b) =
          20 * (Raw.lt a b).size * checkerCostFactor Γ (.lt a b) := budget_sum2
      have hty : Ty.int.size = 1 := rfl
      simp only [inferCounted]
      cases hcase : (expectCounted .int (inferCounted Γ a).1).1 with
      | none => dsimp only; omega
      | some a' => dsimp only; omega
  | eqNat a b iha ihb =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ) (r := .eqNat a b)
      have hsub : a.weight ≤ checkerCostFactor Γ (.eqNat a b) ∧
          b.weight ≤ checkerCostFactor Γ (.eqNat a b) ∧
          a.size ≤ checkerCostFactor Γ (.eqNat a b) ∧
          b.size ≤ checkerCostFactor Γ (.eqNat a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFa : checkerCostFactor Γ a ≤
          checkerCostFactor Γ (.eqNat a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFb : checkerCostFactor Γ b ≤
          checkerCostFactor Γ (.eqNat a b) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have ha := budget_mono (iha Γ) hFa
      have hb := budget_mono (ihb Γ) hFb
      have he1 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := a) .nat
      have he2 := expectCounted_cost_le_of_inferCounted (Γ := Γ) (r := b) .nat
      have hsum : 20 * a.size * checkerCostFactor Γ (.eqNat a b) +
            20 * b.size * checkerCostFactor Γ (.eqNat a b) +
            20 * checkerCostFactor Γ (.eqNat a b) =
          20 * (Raw.eqNat a b).size * checkerCostFactor Γ (.eqNat a b) := budget_sum2
      have hty : Ty.nat.size = 1 := rfl
      simp only [inferCounted]
      cases hcase : (expectCounted .nat (inferCounted Γ a).1).1 with
      | none => dsimp only; omega
      | some a' => dsimp only; omega
  | «repeat» count step init ihc ihs ihi =>
      intro Γ
      have hF := checkerCostFactor_sub_le (Γ := Γ)
        (r := .repeat count step init)
      have hsub : count.weight ≤
            checkerCostFactor Γ (.repeat count step init) ∧
          step.weight ≤ checkerCostFactor Γ (.repeat count step init) ∧
          init.weight ≤ checkerCostFactor Γ (.repeat count step init) ∧
          count.size ≤ checkerCostFactor Γ (.repeat count step init) ∧
          step.size ≤ checkerCostFactor Γ (.repeat count step init) ∧
          init.size ≤ checkerCostFactor Γ (.repeat count step init) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFc : checkerCostFactor Γ count ≤
          checkerCostFactor Γ (.repeat count step init) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFs : checkerCostFactor Γ step ≤
          checkerCostFactor Γ (.repeat count step init) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hFi : checkerCostFactor Γ init ≤
          checkerCostFactor Γ (.repeat count step init) := by
        simp only [checkerCostFactor, Raw.weight, Raw.size]; omega
      have hc := budget_mono (ihc Γ) hFc
      have hs := budget_mono (ihs Γ) hFs
      have hi := budget_mono (ihi Γ) hFi
      have he1 := expectCounted_cost_le_of_inferCounted
        (Γ := Γ) (r := count) .nat
      have hsum : 20 * count.size *
            checkerCostFactor Γ (.repeat count step init) +
            20 * step.size * checkerCostFactor Γ (.repeat count step init) +
            20 * init.size * checkerCostFactor Γ (.repeat count step init) +
            20 * checkerCostFactor Γ (.repeat count step init) =
          20 * (Raw.repeat count step init).size *
            checkerCostFactor Γ (.repeat count step init) := budget_sum3
      have hty : Ty.nat.size = 1 := rfl
      simp only [inferCounted]
      cases hcase : (expectCounted .nat (inferCounted Γ count).1).1 with
      | none => dsimp only; omega
      | some count' =>
          cases hicase : (inferCounted Γ init).1 with
          | none => dsimp only; omega
          | some p =>
              obtain ⟨τ, init'⟩ := p
              have hτ := inferCounted_type_size_le hicase
              have he2 := expectCounted_cost_le_of_inferCounted
                (Γ := Γ) (r := step) (.arrow τ τ)
              have harr : (Ty.arrow τ τ).size = 2 * τ.size + 1 := by
                simp [Ty.size]; omega
              dsimp only; omega

/-- Closed-submission form: with an empty context the checker cost is
`O(size * weight)`, stated without asymptotic notation. -/
theorem inferCounted_cost_le_closed (r : Raw) :
    (inferCounted [] r).2 ≤ 20 * r.size * (r.weight + r.size + 2) := by
  have h := inferCounted_cost_le r []
  simp only [checkerCostFactor, ctxWeight, List.length_nil,
    Nat.zero_add] at h
  exact h

end AxiomLang

#print axioms AxiomLang.inferCounted_fst
#print axioms AxiomLang.inferCounted_cost_le
#print axioms AxiomLang.inferCounted_cost_le_closed
