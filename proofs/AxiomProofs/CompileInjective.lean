import AxiomProofs.PeakFormula
import AxiomProofs.CompileDepth
import AxiomProofs.AddTreeLength

/-! # Compile injectivity on addition trees (lane 1, round 106)

Capstone of the compile-image line (rounds 100–105): the product
compiler is injective on the addition-tree fragment — two addition
trees that compile to the same code are the same tree (same shape
and same leaf values), so a compiled program identifies its checked
source uniquely. This is the converse direction to the no-phantom
results: rounds 101/103 showed phantom readings have no source at
all (`no_raw_compiles_append_pushNat`, `phantom_tails_have_no_source`);
this file shows a genuine reading has exactly one source.

Argument: induction on `AddTreeExpr`. Leaves are distinguished by
their single instruction (`pushNat` vs `pushInt`); a leaf can never
equal an `add` node, because a compiled `add` node is at least three
instructions long (`compile_ne_nil` on both parts) while a leaf
compiles to exactly one. Two `add` nodes with the same code agree
after stripping the final `.add` (`List.append_inj` on lengths), and
the split of the remainder into the two compiled parts is unique
(`compile_split_unique`), so the induction hypotheses apply to both
children. (`cases` on the second derivation discharges the
cross-type cases — `.nat` leaves against `.int` nodes — on its own.)

Scope: pure addition trees (`AddTreeExpr`) only. Injectivity over the
full first-order fragment (including `ite` — which needs a three-way
split lemma — and `var` — which needs an index-uniqueness lemma) is
NOT claimed here and stays open. No `src/` change, no verifier or
trust-boundary change. All theorems below are inductions on the
compiler's definition plus `decide` pins on concrete trees; no
`sorry` / `admit`.
-/

namespace AxiomProofs.CompileInjective

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.AddTreeLength
open AxiomProofs.PeakFormula

/-- A compiled `add` node cannot be a single instruction: both parts
    are non-empty, so the whole node is at least three instructions. -/
theorem add_node_length_ge_three {Γ : List Ty} {a b : Expr Γ .int}
    {code : List Instr} (h : compile (.add a b) = some code) :
    3 ≤ code.length := by
  obtain ⟨ca, cb, hca, hcb, hcode⟩ := compile_add_shape h
  have hca_ne : ca ≠ [] := compile_ne_nil hca
  have hcb_ne : cb ≠ [] := compile_ne_nil hcb
  have h1 : 0 < ca.length :=
    Nat.pos_of_ne_zero (fun hc => hca_ne (List.eq_nil_of_length_eq_zero hc))
  have h2 : 0 < cb.length :=
    Nat.pos_of_ne_zero (fun hc => hcb_ne (List.eq_nil_of_length_eq_zero hc))
  rw [hcode]
  simp only [List.length_append, List.length_singleton]
  omega

/-- The product compiler is injective on addition trees: same code
    implies the same typed expression and the same surface tree. -/
theorem addTree_compile_injective {τ : Ty} {r₁ : Raw} {e₁ : Expr [] τ}
    (h₁ : AddTreeExpr r₁ e₁) :
    ∀ {r₂ : Raw} {e₂ : Expr [] τ}, AddTreeExpr r₂ e₂ →
      ∀ {code : List Instr}, compile e₁ = some code → compile e₂ = some code →
        e₁ = e₂ ∧ r₁ = r₂ := by
  induction h₁ with
  | litNat n =>
      intro r₂ e₂ h₂ code hc₁ hc₂
      cases h₂ with
      | litNat m =>
          simp only [compile, Option.some.injEq] at hc₁ hc₂
          rw [← hc₁] at hc₂
          simp only [List.cons.injEq, Instr.pushNat.injEq] at hc₂
          obtain ⟨rfl, -⟩ := hc₂
          exact ⟨rfl, rfl⟩
  | litInt n =>
      intro r₂ e₂ h₂ code hc₁ hc₂
      cases h₂ with
      | litInt m =>
          simp only [compile, Option.some.injEq] at hc₁ hc₂
          rw [← hc₁] at hc₂
          simp only [List.cons.injEq, Instr.pushInt.injEq] at hc₂
          obtain ⟨rfl, -⟩ := hc₂
          exact ⟨rfl, rfl⟩
      | add ha hb =>
          have hlen := add_node_length_ge_three hc₂
          simp only [compile, Option.some.injEq] at hc₁
          have h2 := congrArg List.length hc₁
          simp only [List.length_cons, List.length_nil] at h2
          omega
  | add _ _ iha ihb =>
      intro r₂ e₂ h₂ code hc₁ hc₂
      cases h₂ with
      | litInt m =>
          have hlen := add_node_length_ge_three hc₁
          simp only [compile, Option.some.injEq] at hc₂
          have h2 := congrArg List.length hc₂
          simp only [List.length_cons, List.length_nil] at h2
          omega
      | add ha hb =>
          obtain ⟨ca, cb, hca, hcb, hcode⟩ := compile_add_shape hc₁
          obtain ⟨ca', cb', hca', hcb', hcode'⟩ := compile_add_shape hc₂
          have hcc : (ca ++ cb) ++ [.add] = (ca' ++ cb') ++ [.add] := by
            rw [← hcode, ← hcode']
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length hcc
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          have hsplit := (List.append_inj hcc hlen).1
          obtain ⟨hca_eq, hcb_eq⟩ :=
            compile_split_unique hca hcb hca' hcb' hsplit
          subst hca_eq
          subst hcb_eq
          obtain ⟨hea, hra⟩ := iha ha hca hca'
          obtain ⟨heb, hrb⟩ := ihb hb hcb hcb'
          exact ⟨by rw [hea, heb], by rw [hra, hrb]⟩

/-! ## Instances: D vs D' (N) -/

/-- D (`(1+2)+(3+4)`) compiles to its 7-instruction code. -/
theorem compile_D_code :
    compile ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4)) : Expr [] .int)) =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add,
        .add] := by
  decide

/-- D' (`(1+2)+(3+3)`) compiles to its 7-instruction code. -/
theorem compile_D'_code :
    compile ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 3)) : Expr [] .int)) =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add,
        .add] := by
  decide

/-- D and D' compile to different code, as injectivity requires: two
    different trees cannot collide. -/
theorem compile_D_ne_D' :
    compile ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4)) : Expr [] .int)) ≠
    compile ((.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 3)) : Expr [] .int)) := by
  decide

#print axioms addTree_compile_injective
#print axioms add_node_length_ge_three
#print axioms compile_D_code
#print axioms compile_D'_code
#print axioms compile_D_ne_D'

end AxiomProofs.CompileInjective
