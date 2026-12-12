import AxiomLang.Typing
import AxiomProofs.Checker

/-!
# Checker soundness and completeness w.r.t. `HasType`

Two directions, relating the checker `infer` (implementation) to the
declarative relation `HasType` (specification, `AxiomLang/Typing.lean`):

- `infer_hasType` (soundness): if the checker accepts `r` at type `τ`,
  then `HasType Γ r τ` holds declaratively.
- `hasType_infer` (completeness): if `HasType Γ r τ` holds, the
  checker accepts `r` at exactly `τ` (returning some typed `Expr`,
  which by `infer_erase` erases back to `r`).

Together: the checker rejects a raw program iff it has no declarative
type.  Rejection is therefore never a false negative for this language
(with annotated binders).  Not covered: parsing text into `Raw`,
resource bounds, capabilities — see `spec/STATUS.json`.
-/

namespace AxiomLang

/-- `lookupVar` agrees with list indexing (soundness direction). -/
theorem lookupVar_get? {Γ : List Ty} {i : Nat} {τ : Ty} {v : Var Γ τ}
    (h : lookupVar Γ i = some ⟨τ, v⟩) : Γ[i]? = some τ := by
  induction Γ generalizing i τ with
  | nil => simp [lookupVar] at h
  | cons σ Γ ih =>
      cases i with
      | zero =>
          simp only [lookupVar, Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          rfl
      | succ i =>
          simp only [lookupVar, Option.map_eq_some_iff] at h
          obtain ⟨⟨τ', v'⟩, hv, h2⟩ := h
          simp only [Sigma.mk.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          simp [ih hv]

/-- `lookupVar` agrees with list indexing (completeness direction). -/
theorem get?_lookupVar {Γ : List Ty} {i : Nat} {τ : Ty}
    (h : Γ[i]? = some τ) : ∃ v : Var Γ τ, lookupVar Γ i = some ⟨τ, v⟩ := by
  induction Γ generalizing i τ with
  | nil => simp at h
  | cons σ Γ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨.zero, rfl⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          obtain ⟨v, hv⟩ := ih h
          exact ⟨.succ v, by simp [lookupVar, hv]⟩

/-- If `expect τ` succeeds on an inference result, that result was at
exactly type `τ` (not merely at some type). -/
theorem expect_infer {Γ : List Ty} {τ : Ty}
    {o : Option (Σ σ, Expr Γ σ)} {e : Expr Γ τ}
    (h : expect τ o = some e) : ∃ e₀, o = some ⟨τ, e₀⟩ := by
  cases o with
  | none => simp [expect] at h
  | some p =>
      obtain ⟨σ, e₀⟩ := p
      simp only [expect] at h
      split at h
      · rename_i hστ
        subst hστ
        exact ⟨e₀, rfl⟩
      · simp at h

/-- `expect τ` succeeds on a result already known to be at type `τ`. -/
theorem expect_self {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    expect τ (some ⟨τ, e⟩) = some e := by
  simp [expect, castExpr]

/-- Soundness: checker acceptance implies declarative typing. -/
theorem infer_hasType : ∀ (r : Raw) (Γ : List Ty) (τ : Ty)
    (e : Expr Γ τ), infer Γ r = some ⟨τ, e⟩ → HasType Γ r τ := by
  intro r
  induction r with
  | litNat n =>
      intro Γ τ e h
      simp only [infer, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .litNat n
  | litInt n =>
      intro Γ τ e h
      simp only [infer, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .litInt n
  | litBool b =>
      intro Γ τ e h
      simp only [infer, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .litBool b
  | var i =>
      intro Γ τ e h
      simp only [infer, Option.map_eq_some_iff] at h
      obtain ⟨⟨τ', v⟩, hv, h2⟩ := h
      simp only [Sigma.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact .var (lookupVar_get? hv)
  | lam dom body ih =>
      intro Γ τ e h
      simp only [infer, Option.map_eq_some_iff] at h
      obtain ⟨⟨τ', e'⟩, he, h2⟩ := h
      simp only [Sigma.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact .lam (ih (dom :: Γ) τ' e' he)
  | app f a ihf iha =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨τf, f'⟩, hf, h⟩ := h
      cases τf with
      | nat => simp at h
      | int => simp at h
      | bool => simp at h
      | arrow σ τ' =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨a', ha, h⟩ := h
          cases h
          obtain ⟨a₀, ha₀⟩ := expect_infer ha
          exact .app (ihf Γ _ f' hf) (iha Γ σ a₀ ha₀)
  | ite c t e' ihc iht ihe =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨c', hc, ⟨τt, t'⟩, ht, e'', he, h⟩ := h
      cases h
      obtain ⟨c₀, hc₀⟩ := expect_infer hc
      obtain ⟨e₀, he₀⟩ := expect_infer he
      exact .ite (ihc Γ .bool c₀ hc₀) (iht Γ τt t' ht) (ihe Γ τt e₀ he₀)
  | add a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨a₀, ha₀⟩ := expect_infer ha
      obtain ⟨b₀, hb₀⟩ := expect_infer hb
      exact .add (iha Γ .int a₀ ha₀) (ihb Γ .int b₀ hb₀)
  | sub a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨a₀, ha₀⟩ := expect_infer ha
      obtain ⟨b₀, hb₀⟩ := expect_infer hb
      exact .sub (iha Γ .int a₀ ha₀) (ihb Γ .int b₀ hb₀)
  | mul a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨a₀, ha₀⟩ := expect_infer ha
      obtain ⟨b₀, hb₀⟩ := expect_infer hb
      exact .mul (iha Γ .int a₀ ha₀) (ihb Γ .int b₀ hb₀)
  | lt a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨a₀, ha₀⟩ := expect_infer ha
      obtain ⟨b₀, hb₀⟩ := expect_infer hb
      exact .lt (iha Γ .int a₀ ha₀) (ihb Γ .int b₀ hb₀)
  | eqNat a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨a₀, ha₀⟩ := expect_infer ha
      obtain ⟨b₀, hb₀⟩ := expect_infer hb
      exact .eqNat (iha Γ .nat a₀ ha₀) (ihb Γ .nat b₀ hb₀)
  | «repeat» count step init ihc ihs ihi =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨count', hc, ⟨τi, init'⟩, hi, step', hs, h⟩ := h
      cases h
      obtain ⟨count₀, hc₀⟩ := expect_infer hc
      obtain ⟨step₀, hs₀⟩ := expect_infer hs
      exact .repeat (ihc Γ .nat count₀ hc₀) (ihs Γ _ step₀ hs₀)
        (ihi Γ τi init' hi)

/-- Completeness: declarative typing implies checker acceptance at
exactly that type. -/
theorem hasType_infer {Γ : List Ty} {r : Raw} {τ : Ty}
    (h : HasType Γ r τ) : ∃ e : Expr Γ τ, infer Γ r = some ⟨τ, e⟩ := by
  induction h with
  | litNat n => exact ⟨.litNat n, rfl⟩
  | litInt n => exact ⟨.litInt n, rfl⟩
  | litBool b => exact ⟨.litBool b, rfl⟩
  | var hv =>
      obtain ⟨v, hlook⟩ := get?_lookupVar hv
      exact ⟨.var v, by simp [infer, hlook]⟩
  | lam _ ih =>
      obtain ⟨e, he⟩ := ih
      exact ⟨.lam e, by simp [infer, he]⟩
  | app _ _ ihf iha =>
      obtain ⟨f', hf⟩ := ihf
      obtain ⟨a', ha⟩ := iha
      refine ⟨.app f' a', ?_⟩
      simp [infer, hf, ha, expect_self]
  | ite _ _ _ ihc iht ihe =>
      obtain ⟨c', hc⟩ := ihc
      obtain ⟨t', ht⟩ := iht
      obtain ⟨e', he⟩ := ihe
      refine ⟨.ite c' t' e', ?_⟩
      simp [infer, hc, ht, he, expect_self]
  | add _ _ iha ihb =>
      obtain ⟨a', ha⟩ := iha
      obtain ⟨b', hb⟩ := ihb
      exact ⟨.add a' b', by simp [infer, ha, hb, expect_self]⟩
  | sub _ _ iha ihb =>
      obtain ⟨a', ha⟩ := iha
      obtain ⟨b', hb⟩ := ihb
      exact ⟨.sub a' b', by simp [infer, ha, hb, expect_self]⟩
  | mul _ _ iha ihb =>
      obtain ⟨a', ha⟩ := iha
      obtain ⟨b', hb⟩ := ihb
      exact ⟨.mul a' b', by simp [infer, ha, hb, expect_self]⟩
  | lt _ _ iha ihb =>
      obtain ⟨a', ha⟩ := iha
      obtain ⟨b', hb⟩ := ihb
      exact ⟨.lt a' b', by simp [infer, ha, hb, expect_self]⟩
  | eqNat _ _ iha ihb =>
      obtain ⟨a', ha⟩ := iha
      obtain ⟨b', hb⟩ := ihb
      exact ⟨.eqNat a' b', by simp [infer, ha, hb, expect_self]⟩
  | «repeat» _ _ _ ihc ihs ihi =>
      obtain ⟨count', hc⟩ := ihc
      obtain ⟨step', hs⟩ := ihs
      obtain ⟨init', hi⟩ := ihi
      refine ⟨.repeat count' step' init', ?_⟩
      simp [infer, hc, hs, hi, expect_self]

/-- The checker rejects `r` in `Γ` iff `r` has no declarative type
there.  (Rejection = `infer` returns `none`.) -/
theorem infer_none_iff {Γ : List Ty} {r : Raw} :
    infer Γ r = none ↔ ∀ τ, ¬ HasType Γ r τ := by
  constructor
  · intro hnone τ htype
    obtain ⟨e, he⟩ := hasType_infer htype
    rw [hnone] at he
    cases he
  · intro hnot
    cases hinf : infer Γ r with
    | none => rfl
    | some p =>
        obtain ⟨τ, e⟩ := p
        exact absurd (infer_hasType r Γ τ e hinf) (hnot τ)

/-- Type uniqueness for the declarative relation: one raw program has
at most one type in a given context.  Follows from completeness (both
typings make the checker accept) and the checker being a function. -/
theorem hasType_unique {Γ : List Ty} {r : Raw} {τ σ : Ty}
    (hτ : HasType Γ r τ) (hσ : HasType Γ r σ) : τ = σ := by
  obtain ⟨eτ, h1⟩ := hasType_infer hτ
  obtain ⟨eσ, h2⟩ := hasType_infer hσ
  rw [h1] at h2
  exact congrArg Sigma.fst (Option.some.inj h2)

end AxiomLang

#print axioms AxiomLang.infer_hasType
#print axioms AxiomLang.hasType_infer
#print axioms AxiomLang.infer_none_iff
#print axioms AxiomLang.hasType_unique

