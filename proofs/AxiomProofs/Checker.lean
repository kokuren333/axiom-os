import AxiomLang.Surface

/-!
# Checker fidelity (Proof Gate front-end)

Main theorem: `infer_erase` — if the checker accepts a raw program,
erasing the resulting typed expression reproduces the raw program
exactly.  Together with intrinsic typing this gives: accepted programs
are well-typed *and* are the program that was submitted, not a rewrite.

Not proved here: completeness (every declaratively well-typed raw
program is accepted), parsing, resource bounds, capabilities.
-/

namespace AxiomLang

theorem lookupVar_index {Γ : List Ty} {i : Nat} {τ : Ty} {v : Var Γ τ}
    (h : lookupVar Γ i = some ⟨τ, v⟩) : v.index = i := by
  induction Γ generalizing i τ with
  | nil => simp [lookupVar] at h
  | cons σ Γ ih =>
      cases i with
      | zero =>
          simp only [lookupVar, Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, h2⟩ := h
          cases h2; rfl
      | succ i =>
          simp only [lookupVar, Option.map_eq_some_iff] at h
          obtain ⟨⟨τ', v'⟩, hv, h2⟩ := h
          simp only [Sigma.mk.injEq] at h2
          obtain ⟨rfl, h3⟩ := h2
          cases h3
          simp [Var.index, ih hv]

/-- If `expect` succeeds, the underlying inferred expression erases the
same way (the cast along a type equality does not change the program). -/
theorem expect_erase {Γ : List Ty} {τ : Ty}
    {o : Option (Σ σ, Expr Γ σ)} {e : Expr Γ τ}
    (h : expect τ o = some e) :
    ∃ σ e₀, o = some ⟨σ, e₀⟩ ∧ e.erase = e₀.erase := by
  cases o with
  | none => simp [expect] at h
  | some p =>
      obtain ⟨σ, e₀⟩ := p
      simp only [expect] at h
      split at h
      · rename_i hτσ
        simp only [Option.some.injEq] at h
        exact ⟨σ, e₀, rfl, by rw [← h]; exact erase_castExpr hτσ e₀⟩
      · simp at h

theorem infer_erase : ∀ (r : Raw) (Γ : List Ty) (τ : Ty) (e : Expr Γ τ),
    infer Γ r = some ⟨τ, e⟩ → e.erase = r := by
  intro r
  induction r with
  | litNat n =>
      intro Γ τ e h
      simp only [infer, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h; cases h2; rfl
  | litInt n =>
      intro Γ τ e h
      simp only [infer, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h; cases h2; rfl
  | litBool b =>
      intro Γ τ e h
      simp only [infer, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h; cases h2; rfl
  | var i =>
      intro Γ τ e h
      simp only [infer, Option.map_eq_some_iff] at h
      obtain ⟨⟨τ', v⟩, hv, h2⟩ := h
      simp only [Sigma.mk.injEq] at h2
      obtain ⟨rfl, h3⟩ := h2; cases h3
      simp [Expr.erase, lookupVar_index hv]
  | lam dom body ih =>
      intro Γ τ e h
      simp only [infer, Option.map_eq_some_iff] at h
      obtain ⟨⟨τ', e'⟩, he, h2⟩ := h
      simp only [Sigma.mk.injEq] at h2
      obtain ⟨rfl, h3⟩ := h2; cases h3
      simp [Expr.erase, ih (dom :: Γ) τ' e' he]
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
          obtain ⟨σa, a₀, ha₀, herase⟩ := expect_erase ha
          simp [Expr.erase, ihf Γ _ f' hf, herase, iha Γ σa a₀ ha₀]
  | ite c t e' ihc iht ihe =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨c', hc, h⟩ := h
      obtain ⟨⟨τt, t'⟩, ht, h⟩ := h
      obtain ⟨e'', he, h⟩ := h
      cases h
      obtain ⟨σc, c₀, hc₀, hce⟩ := expect_erase hc
      obtain ⟨σe, e₀, he₀, hee⟩ := expect_erase he
      simp [Expr.erase, hce, ihc Γ σc c₀ hc₀, iht Γ τt t' ht,
        hee, ihe Γ σe e₀ he₀]
  | add a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨σa, a₀, ha₀, hae⟩ := expect_erase ha
      obtain ⟨σb, b₀, hb₀, hbe⟩ := expect_erase hb
      simp [Expr.erase, hae, iha Γ σa a₀ ha₀, hbe, ihb Γ σb b₀ hb₀]
  | sub a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨σa, a₀, ha₀, hae⟩ := expect_erase ha
      obtain ⟨σb, b₀, hb₀, hbe⟩ := expect_erase hb
      simp [Expr.erase, hae, iha Γ σa a₀ ha₀, hbe, ihb Γ σb b₀ hb₀]
  | mul a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨σa, a₀, ha₀, hae⟩ := expect_erase ha
      obtain ⟨σb, b₀, hb₀, hbe⟩ := expect_erase hb
      simp [Expr.erase, hae, iha Γ σa a₀ ha₀, hbe, ihb Γ σb b₀ hb₀]
  | lt a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨σa, a₀, ha₀, hae⟩ := expect_erase ha
      obtain ⟨σb, b₀, hb₀, hbe⟩ := expect_erase hb
      simp [Expr.erase, hae, iha Γ σa a₀ ha₀, hbe, ihb Γ σb b₀ hb₀]
  | eqNat a b iha ihb =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, h⟩ := h
      cases h
      obtain ⟨σa, a₀, ha₀, hae⟩ := expect_erase ha
      obtain ⟨σb, b₀, hb₀, hbe⟩ := expect_erase hb
      simp [Expr.erase, hae, iha Γ σa a₀ ha₀, hbe, ihb Γ σb b₀ hb₀]
  | «repeat» count step init ihc ihs ihi =>
      intro Γ τ e h
      simp only [infer, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨count', hc, ⟨τi, init'⟩, hi, step', hs, h⟩ := h
      cases h
      obtain ⟨σc, c₀, hc₀, hce⟩ := expect_erase hc
      obtain ⟨σs, s₀, hs₀, hse⟩ := expect_erase hs
      simp [Expr.erase, hce, ihc Γ σc c₀ hc₀, hse, ihs Γ σs s₀ hs₀,
        ihi Γ τi init' hi]

/-- Accepted closed programs evaluate (type safety through the gate). -/
theorem infer_eval {r : Raw} {τ : Ty} {e : Expr [] τ}
    (_h : infer [] r = some ⟨τ, e⟩) : ∃ v : τ.denote, e.eval .nil = v :=
  ⟨e.eval .nil, rfl⟩

end AxiomLang

#print axioms AxiomLang.infer_erase
#print axioms AxiomLang.lookupVar_index
