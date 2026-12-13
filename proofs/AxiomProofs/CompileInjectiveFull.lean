import AxiomProofs.CompileInjective
import AxiomProofs.Checker

/-! # Compile injectivity on the full first-order fragment (lane 1, round 108)

Closes the open item left by round 106 (`CompileInjective.lean`):
injectivity over the full first-order fragment — including `ite`
(which needs a three-way split lemma) and `var` (which needs an
index-uniqueness lemma) — not just addition trees.

- `varIndex_injective`: two variables in the same context with the
  same de Bruijn index are the same variable, so `.load i` identifies
  its source variable.
- `ite_split_unique`: the three-way split of an `ite` code
  `(cc ++ ct) ++ ce ++ [.select]` is unique. The first split reuses
  `split_unique_aux` with the second part `ct ++ ce` (every non-empty
  prefix of it has depth `≥ 1`: inside `ct` by `compile_prefix_depth`,
  past `ct` by `depthAfter ct = 1` plus the `ce` prefix bound); the
  second split is `compile_split_unique` on `ct ++ ce`.
- `compile_injective_full`: same code implies the same typed
  expression, for every expression in the compiled fragment
  (`litNat` / `litInt` / `litBool` / `var` / `ite` / `add` / `sub` /
  `mul` / `lt` / `eqNat`). `lam` / `app` / `repeat` do not compile
  (`compile = none`), so they never appear. Leaves are distinguished
  by their single instruction; a leaf never equals a node (length 1
  vs `≥ 3`); two nodes with different last operators contradict via
  `List.append_inj`; two nodes with the same operator agree after
  stripping it and the split is unique, so the induction hypotheses
  apply to the children.
- `compile_injective_full_raw`: the same statement on surface syntax,
  via `infer_erase` (the checker does not rewrite the program).

Scope note (lane 3 round 86, R86-3): `compile_injective_full` fixes
the context `Γ` and the type `τ`.  With a different context or type
the same code can be the compile output of a different typed
expression — e.g. `compile ((.var.zero : Expr [.int] .int)) =
compile ((.var.zero : Expr [.nat] .nat)) = some [.load 0]`
(pinned by `rfl` in `tests/adversarial/Round86ParseRoundTripAttack.lean`).
Injectivity holds only within one fixed `(Γ, τ)`.

No `src/` change, no verifier or trust-boundary change. All theorems
below are inductions on the compiler's definition plus `decide` pins
on concrete programs; no `sorry` / `admit`.
-/

namespace AxiomProofs.CompileInjectiveFull

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.CompileImage
open AxiomProofs.CompileInjective
open AxiomProofs.PeakFormula

/-- De Bruijn indices identify variables in the same context: two
    variables with the same index are the same variable. -/
theorem varIndex_injective {Γ : List Ty} {τ : Ty} (x : Var Γ τ) :
    ∀ {y : Var Γ τ}, x.index = y.index → x = y := by
  induction x with
  | zero =>
      intro y h
      cases y with
      | zero => rfl
      | succ y => simp only [Var.index] at h; omega
  | succ x ih =>
      intro y h
      cases y with
      | zero => simp only [Var.index] at h; omega
      | succ y =>
          simp only [Var.index] at h
          rw [ih (by omega : x.index = y.index)]

/-- The compiled shape of a `var`: a single `.load` of its index. -/
theorem compile_var_shape {Γ : List Ty} {τ : Ty} {x : Var Γ τ}
    {code : List Instr} (h : compile (.var x) = some code) :
    code = [.load x.index] := by
  simp only [compile] at h
  split at h
  · simp only [Option.some.injEq] at h; exact h.symm
  · simp at h

/-- A two-part compiled code with a trailing operator is at least
    three instructions long (both parts are non-empty). -/
theorem concat_code_length_ge_three {ca cb : List Instr} {op : Instr}
    (hca : ca ≠ []) (hcb : cb ≠ []) :
    3 ≤ ((ca ++ cb) ++ [op]).length := by
  simp only [List.length_append, List.length_singleton]
  have h1 : 0 < ca.length :=
    Nat.pos_of_ne_zero (fun hc => hca (List.eq_nil_of_length_eq_zero hc))
  have h2 : 0 < cb.length :=
    Nat.pos_of_ne_zero (fun hc => hcb (List.eq_nil_of_length_eq_zero hc))
  omega

/-- A three-part compiled code with a trailing operator is at least
    four instructions long (all three parts are non-empty). -/
theorem ite_code_length_ge_four {cc ct ce : List Instr} {op : Instr}
    (hcc : cc ≠ []) (hct : ct ≠ []) (hce : ce ≠ []) :
    4 ≤ ((cc ++ ct) ++ ce ++ [op]).length := by
  simp only [List.length_append, List.length_singleton]
  have h1 : 0 < cc.length :=
    Nat.pos_of_ne_zero (fun hc => hcc (List.eq_nil_of_length_eq_zero hc))
  have h2 : 0 < ct.length :=
    Nat.pos_of_ne_zero (fun hc => hct (List.eq_nil_of_length_eq_zero hc))
  have h3 : 0 < ce.length :=
    Nat.pos_of_ne_zero (fun hc => hce (List.eq_nil_of_length_eq_zero hc))
  omega

/-- The compiled shape of a `.sub` node (mirrors `compile_add_shape`). -/
theorem compile_sub_shape {Γ : List Ty} {a b : Expr Γ .int}
    {code : List Instr} (h : compile (.sub a b) = some code) :
    ∃ ca cb : List Instr, compile a = some ca ∧ compile b = some cb ∧
      code = (ca ++ cb) ++ [.sub] := by
  by_cases hca : compile a = none
  · simp [compile, hca] at h
  · obtain ⟨ca, hca⟩ := (Option.eq_none_or_eq_some _).resolve_left hca
    by_cases hcb : compile b = none
    · simp [compile, hca, hcb] at h
    · obtain ⟨cb, hcb⟩ := (Option.eq_none_or_eq_some _).resolve_left hcb
      simp only [compile, hca, hcb, Option.some.injEq] at h
      exact ⟨ca, cb, hca, hcb, h.symm⟩

/-- The compiled shape of a `.mul` node (mirrors `compile_add_shape`). -/
theorem compile_mul_shape {Γ : List Ty} {a b : Expr Γ .int}
    {code : List Instr} (h : compile (.mul a b) = some code) :
    ∃ ca cb : List Instr, compile a = some ca ∧ compile b = some cb ∧
      code = (ca ++ cb) ++ [.mul] := by
  by_cases hca : compile a = none
  · simp [compile, hca] at h
  · obtain ⟨ca, hca⟩ := (Option.eq_none_or_eq_some _).resolve_left hca
    by_cases hcb : compile b = none
    · simp [compile, hca, hcb] at h
    · obtain ⟨cb, hcb⟩ := (Option.eq_none_or_eq_some _).resolve_left hcb
      simp only [compile, hca, hcb, Option.some.injEq] at h
      exact ⟨ca, cb, hca, hcb, h.symm⟩

/-- The compiled shape of a `.lt` node (mirrors `compile_add_shape`). -/
theorem compile_lt_shape {Γ : List Ty} {a b : Expr Γ .int}
    {code : List Instr} (h : compile (.lt a b) = some code) :
    ∃ ca cb : List Instr, compile a = some ca ∧ compile b = some cb ∧
      code = (ca ++ cb) ++ [.lt] := by
  by_cases hca : compile a = none
  · simp [compile, hca] at h
  · obtain ⟨ca, hca⟩ := (Option.eq_none_or_eq_some _).resolve_left hca
    by_cases hcb : compile b = none
    · simp [compile, hca, hcb] at h
    · obtain ⟨cb, hcb⟩ := (Option.eq_none_or_eq_some _).resolve_left hcb
      simp only [compile, hca, hcb, Option.some.injEq] at h
      exact ⟨ca, cb, hca, hcb, h.symm⟩

/-- The compiled shape of an `.eqNat` node (mirrors
    `compile_add_shape`; the arguments are `.nat`, not `.int`). -/
theorem compile_eqNat_shape {Γ : List Ty} {a b : Expr Γ .nat}
    {code : List Instr} (h : compile (.eqNat a b) = some code) :
    ∃ ca cb : List Instr, compile a = some ca ∧ compile b = some cb ∧
      code = (ca ++ cb) ++ [.eqNat] := by
  by_cases hca : compile a = none
  · simp [compile, hca] at h
  · obtain ⟨ca, hca⟩ := (Option.eq_none_or_eq_some _).resolve_left hca
    by_cases hcb : compile b = none
    · simp [compile, hca, hcb] at h
    · obtain ⟨cb, hcb⟩ := (Option.eq_none_or_eq_some _).resolve_left hcb
      simp only [compile, hca, hcb, Option.some.injEq] at h
      exact ⟨ca, cb, hca, hcb, h.symm⟩

/-- The compiled shape of an `.ite` node: the condition, then-branch
    and else-branch codes, then a single `.select`. -/
theorem compile_ite_shape {Γ : List Ty} {τ : Ty} {c : Expr Γ .bool}
    {t e : Expr Γ τ} {code : List Instr}
    (h : compile (.ite c t e) = some code) :
    ∃ cc ct ce : List Instr, compile c = some cc ∧ compile t = some ct ∧
      compile e = some ce ∧ code = (cc ++ ct) ++ ce ++ [.select] := by
  by_cases hcc : compile c = none
  · simp [compile, hcc] at h
  · obtain ⟨cc, hcc⟩ := (Option.eq_none_or_eq_some _).resolve_left hcc
    by_cases hct : compile t = none
    · simp [compile, hcc, hct] at h
    · obtain ⟨ct, hct⟩ := (Option.eq_none_or_eq_some _).resolve_left hct
      by_cases hce : compile e = none
      · simp [compile, hcc, hct, hce] at h
      · obtain ⟨ce, hce⟩ := (Option.eq_none_or_eq_some _).resolve_left hce
        simp only [compile, hcc, hct, hce, Option.some.injEq] at h
        exact ⟨cc, ct, ce, hcc, hct, hce, h.symm⟩

/-- The three-way split of an `ite` code is unique: the condition
    code is forced by `split_unique_aux` (the remainder `ct ++ ce`
    has all non-empty prefixes at depth `≥ 1`), and the remaining
    two-way split by `compile_split_unique`. -/
theorem ite_split_unique {Γ : List Ty} {τ : Ty}
    {c₁ c₂ : Expr Γ .bool} {t₁ t₂ e₁ e₂ : Expr Γ τ}
    {cc₁ ct₁ ce₁ cc₂ ct₂ ce₂ : List Instr}
    (hc₁ : compile c₁ = some cc₁) (ht₁ : compile t₁ = some ct₁)
    (he₁ : compile e₁ = some ce₁)
    (hc₂ : compile c₂ = some cc₂) (ht₂ : compile t₂ = some ct₂)
    (he₂ : compile e₂ = some ce₂)
    (h : (cc₁ ++ ct₁) ++ ce₁ = (cc₂ ++ ct₂) ++ ce₂) :
    cc₁ = cc₂ ∧ ct₁ = ct₂ ∧ ce₁ = ce₂ := by
  have hpre₁ : ∀ {p : List Instr}, p ≠ [] → p <+: ct₁ ++ ce₁ →
      1 ≤ depthAfter p := by
    intro p hpne hpre
    rcases List.prefix_or_prefix_of_prefix hpre ⟨ce₁, rfl⟩ with h1 | h2
    · exact compile_prefix_depth t₁ ht₁ hpne h1
    · obtain ⟨m, hm, hmr⟩ := isPrefix_append_peel hpre rfl h2
      rw [hm, depthAfter_append, compile_depth t₁ ht₁]
      by_cases hm0 : m = []
      · subst hm0; simp [depthAfter]
      · have h1 := compile_prefix_depth e₁ he₁ hm0 hmr; omega
  have hpre₂ : ∀ {p : List Instr}, p ≠ [] → p <+: ct₂ ++ ce₂ →
      1 ≤ depthAfter p := by
    intro p hpne hpre
    rcases List.prefix_or_prefix_of_prefix hpre ⟨ce₂, rfl⟩ with h1 | h2
    · exact compile_prefix_depth t₂ ht₂ hpne h1
    · obtain ⟨m, hm, hmr⟩ := isPrefix_append_peel hpre rfl h2
      rw [hm, depthAfter_append, compile_depth t₂ ht₂]
      by_cases hm0 : m = []
      · subst hm0; simp [depthAfter]
      · have h1 := compile_prefix_depth e₂ he₂ hm0 hmr; omega
  have h' : cc₁ ++ (ct₁ ++ ce₁) = cc₂ ++ (ct₂ ++ ce₂) := by
    rw [← List.append_assoc, ← List.append_assoc]; exact h
  rcases Nat.lt_trichotomy cc₁.length cc₂.length with hlt | heq | hgt
  · exact (split_unique_aux (compile_depth c₁ hc₁) (compile_depth c₂ hc₂)
      hpre₁ hlt h').elim
  · obtain ⟨hcc, hrest⟩ := List.append_inj h' heq
    obtain ⟨hct, hce⟩ := compile_split_unique ht₁ he₁ ht₂ he₂ hrest
    exact ⟨hcc, hct, hce⟩
  · exact (split_unique_aux (compile_depth c₂ hc₂) (compile_depth c₁ hc₁)
      hpre₂ hgt h'.symm).elim

/-- Two codes ending in different single operators cannot be equal
    when their bodies have the same length. -/
theorem append_singleton_ne_of_ne {l₁ l₂ : List Instr} {i₁ i₂ : Instr}
    (hne : i₁ ≠ i₂) (hlen : l₁.length = l₂.length)
    (h : l₁ ++ [i₁] = l₂ ++ [i₂]) : False := by
  have h2 := (List.append_inj h hlen).2
  exact hne (List.cons.inj h2).1

/-- The product compiler is injective on the full first-order
    fragment: same code implies the same typed expression. -/
theorem compile_injective_full {Γ : List Ty} {τ : Ty} (e₁ : Expr Γ τ) :
    ∀ {e₂ : Expr Γ τ} {code : List Instr},
      compile e₁ = some code → compile e₂ = some code → e₁ = e₂ := by
  induction e₁ with
  | litNat n =>
      intro e₂ code hc₁ hc₂
      have h₁ : code = [.pushNat n] := by
        simp only [compile, Option.some.injEq] at hc₁; exact hc₁.symm
      cases e₂ with
      | litNat m =>
          have h₂ : code = [.pushNat m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₁] at h₂
          obtain rfl : n = m := Instr.pushNat.inj (List.cons.inj h₂).1
          rfl
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₁] at h₂; simp at h₂
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : 4 ≤ code.length := by
            rw [h₂]
            exact ite_code_length_ge_four (compile_ne_nil hcc)
              (compile_ne_nil hct) (compile_ne_nil hce)
          rw [h₁] at hlen; simp at hlen
      | «repeat» _ _ _ => simp [compile] at hc₂
  | litInt n =>
      intro e₂ code hc₁ hc₂
      have h₁ : code = [.pushInt n] := by
        simp only [compile, Option.some.injEq] at hc₁; exact hc₁.symm
      cases e₂ with
      | litInt m =>
          have h₂ : code = [.pushInt m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₁] at h₂
          obtain rfl : n = m := Instr.pushInt.inj (List.cons.inj h₂).1
          rfl
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₁] at h₂; simp at h₂
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : 4 ≤ code.length := by
            rw [h₂]
            exact ite_code_length_ge_four (compile_ne_nil hcc)
              (compile_ne_nil hct) (compile_ne_nil hce)
          rw [h₁] at hlen; simp at hlen
      | add a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_add_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | sub a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_sub_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | mul a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_mul_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | «repeat» _ _ _ => simp [compile] at hc₂
  | litBool b =>
      intro e₂ code hc₁ hc₂
      have h₁ : code = [.pushBool b] := by
        simp only [compile, Option.some.injEq] at hc₁; exact hc₁.symm
      cases e₂ with
      | litBool b' =>
          have h₂ : code = [.pushBool b'] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₁] at h₂
          obtain rfl : b = b' := Instr.pushBool.inj (List.cons.inj h₂).1
          rfl
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₁] at h₂; simp at h₂
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : 4 ≤ code.length := by
            rw [h₂]
            exact ite_code_length_ge_four (compile_ne_nil hcc)
              (compile_ne_nil hct) (compile_ne_nil hce)
          rw [h₁] at hlen; simp at hlen
      | lt a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_lt_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | eqNat a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_eqNat_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | «repeat» _ _ _ => simp [compile] at hc₂
  | var x =>
      intro e₂ code hc₁ hc₂
      have h₁ := compile_var_shape hc₁
      cases e₂ with
      | litNat m =>
          have h₂ : code = [.pushNat m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₁] at h₂; simp at h₂
      | litInt m =>
          have h₂ : code = [.pushInt m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₁] at h₂; simp at h₂
      | litBool b =>
          have h₂ : code = [.pushBool b] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₁] at h₂; simp at h₂
      | var y =>
          have h₂ := compile_var_shape hc₂
          rw [h₁] at h₂
          have hidx : x.index = y.index :=
            Instr.load.inj (List.cons.inj h₂).1
          rw [varIndex_injective x hidx]
      | lam _ => simp [compile] at hc₂
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : 4 ≤ code.length := by
            rw [h₂]
            exact ite_code_length_ge_four (compile_ne_nil hcc)
              (compile_ne_nil hct) (compile_ne_nil hce)
          rw [h₁] at hlen; simp at hlen
      | add a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_add_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | sub a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_sub_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | mul a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_mul_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | lt a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_lt_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | eqNat a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_eqNat_shape hc₂
          have hlen : 3 ≤ code.length := by
            rw [h₂]
            exact concat_code_length_ge_three (compile_ne_nil hca)
              (compile_ne_nil hcb)
          rw [h₁] at hlen; simp at hlen
      | «repeat» _ _ _ => simp [compile] at hc₂
  | lam _ => intro e₂ code hc₁ hc₂; simp [compile] at hc₁
  | app _ _ => intro e₂ code hc₁ hc₂; simp [compile] at hc₁
  | ite c t e ihc iht ihe =>
      intro e₂ code hc₁ hc₂
      obtain ⟨cc, ct, ce, hcc, hct, hce, hcode₁⟩ := compile_ite_shape hc₁
      have hlen₁ : 4 ≤ code.length := by
        rw [hcode₁]
        exact ite_code_length_ge_four (compile_ne_nil hcc)
          (compile_ne_nil hct) (compile_ne_nil hce)
      cases e₂ with
      | litNat m =>
          have h₂ : code = [.pushNat m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | litInt m =>
          have h₂ : code = [.pushInt m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | litBool b =>
          have h₂ : code = [.pushBool b] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₂] at hlen₁; simp at hlen₁
      | lam _ => simp [compile] at hc₂
      | app _ _ => simp [compile] at hc₂
      | ite c' t' e' =>
          obtain ⟨cc', ct', ce', hcc', hct', hce', hcode₂⟩ :=
            compile_ite_shape hc₂
          have hsel : (cc ++ ct) ++ ce = (cc' ++ ct') ++ ce' := by
            have hcc_eq : ((cc ++ ct) ++ ce) ++ [.select] =
                ((cc' ++ ct') ++ ce') ++ [.select] := by
              rw [← hcode₁, ← hcode₂]
            have hlen : ((cc ++ ct) ++ ce).length =
                ((cc' ++ ct') ++ ce').length := by
              have hl := congrArg List.length hcc_eq
              simp only [List.length_append, List.length_singleton] at hl ⊢
              omega
            exact (List.append_inj hcc_eq hlen).1
          obtain ⟨hcc_eq, hct_eq, hce_eq⟩ :=
            ite_split_unique hcc hct hce hcc' hct' hce' hsel
          subst hcc_eq; subst hct_eq; subst hce_eq
          obtain rfl : c = c' := ihc hcc hcc'
          obtain rfl : t = t' := iht hct hct'
          obtain rfl : e = e' := ihe hce hce'
          rfl
      | add a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_add_shape hc₂
          have hlen : ((cc ++ ct) ++ ce).length = (ca ++ cb).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | sub a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_sub_shape hc₂
          have hlen : ((cc ++ ct) ++ ce).length = (ca ++ cb).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | mul a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_mul_shape hc₂
          have hlen : ((cc ++ ct) ++ ce).length = (ca ++ cb).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | lt a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_lt_shape hc₂
          have hlen : ((cc ++ ct) ++ ce).length = (ca ++ cb).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | eqNat a b =>
          obtain ⟨ca, cb, hca, hcb, h₂⟩ := compile_eqNat_shape hc₂
          have hlen : ((cc ++ ct) ++ ce).length = (ca ++ cb).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | «repeat» _ _ _ => simp [compile] at hc₂
  | add a b iha ihb =>
      intro e₂ code hc₁ hc₂
      obtain ⟨ca, cb, hca, hcb, hcode₁⟩ := compile_add_shape hc₁
      have hlen₁ : 3 ≤ code.length := by
        rw [hcode₁]
        exact concat_code_length_ge_three (compile_ne_nil hca)
          (compile_ne_nil hcb)
      cases e₂ with
      | litInt m =>
          have h₂ : code = [.pushInt m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₂] at hlen₁; simp at hlen₁
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : (ca ++ cb).length = ((cc ++ ct) ++ ce).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | add a' b' =>
          obtain ⟨ca', cb', hca', hcb', hcode₂⟩ := compile_add_shape hc₂
          have hcc : (ca ++ cb) ++ [.add] = (ca' ++ cb') ++ [.add] := by
            rw [← hcode₁, ← hcode₂]
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length hcc
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          have hsplit := (List.append_inj hcc hlen).1
          obtain ⟨hca_eq, hcb_eq⟩ :=
            compile_split_unique hca hcb hca' hcb' hsplit
          subst hca_eq; subst hcb_eq
          obtain rfl : a = a' := iha hca hca'
          obtain rfl : b = b' := ihb hcb hcb'
          rfl
      | sub a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_sub_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | mul a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_mul_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | «repeat» _ _ _ => simp [compile] at hc₂
  | sub a b iha ihb =>
      intro e₂ code hc₁ hc₂
      obtain ⟨ca, cb, hca, hcb, hcode₁⟩ := compile_sub_shape hc₁
      have hlen₁ : 3 ≤ code.length := by
        rw [hcode₁]
        exact concat_code_length_ge_three (compile_ne_nil hca)
          (compile_ne_nil hcb)
      cases e₂ with
      | litInt m =>
          have h₂ : code = [.pushInt m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₂] at hlen₁; simp at hlen₁
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : (ca ++ cb).length = ((cc ++ ct) ++ ce).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | add a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_add_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | sub a' b' =>
          obtain ⟨ca', cb', hca', hcb', hcode₂⟩ := compile_sub_shape hc₂
          have hcc : (ca ++ cb) ++ [.sub] = (ca' ++ cb') ++ [.sub] := by
            rw [← hcode₁, ← hcode₂]
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length hcc
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          have hsplit := (List.append_inj hcc hlen).1
          obtain ⟨hca_eq, hcb_eq⟩ :=
            compile_split_unique hca hcb hca' hcb' hsplit
          subst hca_eq; subst hcb_eq
          obtain rfl : a = a' := iha hca hca'
          obtain rfl : b = b' := ihb hcb hcb'
          rfl
      | mul a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_mul_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | «repeat» _ _ _ => simp [compile] at hc₂
  | mul a b iha ihb =>
      intro e₂ code hc₁ hc₂
      obtain ⟨ca, cb, hca, hcb, hcode₁⟩ := compile_mul_shape hc₁
      have hlen₁ : 3 ≤ code.length := by
        rw [hcode₁]
        exact concat_code_length_ge_three (compile_ne_nil hca)
          (compile_ne_nil hcb)
      cases e₂ with
      | litInt m =>
          have h₂ : code = [.pushInt m] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₂] at hlen₁; simp at hlen₁
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : (ca ++ cb).length = ((cc ++ ct) ++ ce).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | add a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_add_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | sub a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_sub_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | mul a' b' =>
          obtain ⟨ca', cb', hca', hcb', hcode₂⟩ := compile_mul_shape hc₂
          have hcc : (ca ++ cb) ++ [.mul] = (ca' ++ cb') ++ [.mul] := by
            rw [← hcode₁, ← hcode₂]
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length hcc
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          have hsplit := (List.append_inj hcc hlen).1
          obtain ⟨hca_eq, hcb_eq⟩ :=
            compile_split_unique hca hcb hca' hcb' hsplit
          subst hca_eq; subst hcb_eq
          obtain rfl : a = a' := iha hca hca'
          obtain rfl : b = b' := ihb hcb hcb'
          rfl
      | «repeat» _ _ _ => simp [compile] at hc₂
  | lt a b iha ihb =>
      intro e₂ code hc₁ hc₂
      obtain ⟨ca, cb, hca, hcb, hcode₁⟩ := compile_lt_shape hc₁
      have hlen₁ : 3 ≤ code.length := by
        rw [hcode₁]
        exact concat_code_length_ge_three (compile_ne_nil hca)
          (compile_ne_nil hcb)
      cases e₂ with
      | litBool b =>
          have h₂ : code = [.pushBool b] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₂] at hlen₁; simp at hlen₁
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : (ca ++ cb).length = ((cc ++ ct) ++ ce).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | lt a' b' =>
          obtain ⟨ca', cb', hca', hcb', hcode₂⟩ := compile_lt_shape hc₂
          have hcc : (ca ++ cb) ++ [.lt] = (ca' ++ cb') ++ [.lt] := by
            rw [← hcode₁, ← hcode₂]
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length hcc
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          have hsplit := (List.append_inj hcc hlen).1
          obtain ⟨hca_eq, hcb_eq⟩ :=
            compile_split_unique hca hcb hca' hcb' hsplit
          subst hca_eq; subst hcb_eq
          obtain rfl : a = a' := iha hca hca'
          obtain rfl : b = b' := ihb hcb hcb'
          rfl
      | eqNat a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_eqNat_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | «repeat» _ _ _ => simp [compile] at hc₂
  | eqNat a b iha ihb =>
      intro e₂ code hc₁ hc₂
      obtain ⟨ca, cb, hca, hcb, hcode₁⟩ := compile_eqNat_shape hc₁
      have hlen₁ : 3 ≤ code.length := by
        rw [hcode₁]
        exact concat_code_length_ge_three (compile_ne_nil hca)
          (compile_ne_nil hcb)
      cases e₂ with
      | litBool b =>
          have h₂ : code = [.pushBool b] := by
            simp only [compile, Option.some.injEq] at hc₂; exact hc₂.symm
          rw [h₂] at hlen₁; simp at hlen₁
      | var x =>
          have h₂ := compile_var_shape hc₂
          rw [h₂] at hlen₁; simp at hlen₁
      | app _ _ => simp [compile] at hc₂
      | ite c t e =>
          obtain ⟨cc, ct, ce, hcc, hct, hce, h₂⟩ := compile_ite_shape hc₂
          have hlen : (ca ++ cb).length = ((cc ++ ct) ++ ce).length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | lt a' b' =>
          obtain ⟨ca', cb', hca', hcb', h₂⟩ := compile_lt_shape hc₂
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length (hcode₁.symm.trans h₂)
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          exact (append_singleton_ne_of_ne (by simp) hlen
            (hcode₁.symm.trans h₂)).elim
      | eqNat a' b' =>
          obtain ⟨ca', cb', hca', hcb', hcode₂⟩ := compile_eqNat_shape hc₂
          have hcc : (ca ++ cb) ++ [.eqNat] = (ca' ++ cb') ++ [.eqNat] := by
            rw [← hcode₁, ← hcode₂]
          have hlen : (ca ++ cb).length = (ca' ++ cb').length := by
            have hl := congrArg List.length hcc
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          have hsplit := (List.append_inj hcc hlen).1
          obtain ⟨hca_eq, hcb_eq⟩ :=
            compile_split_unique hca hcb hca' hcb' hsplit
          subst hca_eq; subst hcb_eq
          obtain rfl : a = a' := iha hca hca'
          obtain rfl : b = b' := ihb hcb hcb'
          rfl
      | «repeat» _ _ _ => simp [compile] at hc₂
  | «repeat» _ _ _ => intro e₂ code hc₁ hc₂; simp [compile] at hc₁

/-! ## Surface-syntax corollary and instances -/

/-- Same code from two checked surface programs means the same
    surface program: the checker does not rewrite what it accepts
    (`infer_erase`), and the compiler is injective on the result. -/
theorem compile_injective_full_raw {r₁ r₂ : Raw} {τ : Ty}
    {e₁ e₂ : Expr [] τ}
    (h₁ : infer [] r₁ = some ⟨τ, e₁⟩)
    (h₂ : infer [] r₂ = some ⟨τ, e₂⟩)
    {code : List Instr} (hc₁ : compile e₁ = some code)
    (hc₂ : compile e₂ = some code) : r₁ = r₂ := by
  have he : e₁ = e₂ := compile_injective_full e₁ hc₁ hc₂
  have e1 := infer_erase r₁ [] τ e₁ h₁
  have e2 := infer_erase r₂ [] τ e₂ h₂
  rw [← e1, ← e2, he]

/-- An `ite` compiles to condition, then-branch, else-branch, `.select`. -/
theorem compile_ite_code :
    compile ((.ite (.litBool true) (.litInt 1) (.litInt 2) :
      Expr [] .int)) =
      some [.pushBool true, .pushInt 1, .pushInt 2, .select] := by decide

/-- Flipping the condition changes the code, as injectivity requires. -/
theorem compile_ite_swap_ne :
    compile ((.ite (.litBool true) (.litInt 1) (.litInt 2) :
      Expr [] .int)) ≠
    compile ((.ite (.litBool false) (.litInt 1) (.litInt 2) :
      Expr [] .int)) := by decide

/-- Two different variables in the same context compile differently
    (`.load 0` vs `.load 1`). -/
theorem compile_var_load_ne :
    compile ((.var .zero : Expr [.int, .int] .int)) ≠
    compile ((.var (.succ .zero) : Expr [.int, .int] .int)) := by decide

/-- An `ite` and an `add` never share code (last operator differs). -/
theorem compile_ite_ne_add :
    compile ((.ite (.litBool true) (.litInt 1) (.litInt 2) :
      Expr [] .int)) ≠
    compile ((.add (.litInt 1) (.litInt 2) : Expr [] .int)) := by decide

#print axioms varIndex_injective
#print axioms compile_ite_shape
#print axioms ite_split_unique
#print axioms compile_injective_full
#print axioms compile_injective_full_raw
#print axioms compile_ite_code
#print axioms compile_ite_swap_ne
#print axioms compile_var_load_ne
#print axioms compile_ite_ne_add

end AxiomProofs.CompileInjectiveFull
