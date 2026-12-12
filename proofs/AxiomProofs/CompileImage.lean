import AxiomProofs.ReceiverSourceCompare

/-! # Compile image: the last instruction names the root (lane 1, round 101)

Open point closed here: lane 2 round 84 §1 and lane 1 round 100
(`ReceiverSourceCompare.lean`) both left unproved that no `Raw`
compiles to `codeOnes7 ++ [.pushNat 0]` — the 78-bit phantom
reading of A. The question needs a compile-surjectivity argument:
which instruction sequences are the product compiler's output at
all? This file proves the first step, a complete characterisation
of the LAST instruction of a compiled program.

The product compiler (`AxiomVM.compile`, first-order fragment) is
defined by recursion on the expression, and every clause that
succeeds appends exactly one final instruction determined by the
root constructor: literals and variables compile to a single
push/load, `ite` ends in `.select`, and each binary operator ends
in its own operator instruction. Hence the last instruction of any
compiled program names the root constructor, and a program ending
in `.pushNat` after a non-empty prefix is not a compile output at
all: only a literal compiles to a trailing `.pushNat`, and then it
is the whole program.

Consequences pinned here:
- `compile_append_pushNat`: `compile e = some (code ++ [.pushNat n])`
  implies `code = []`.
- `no_raw_compiles_append_pushNat`: no checked source compiles to
  `code ++ [.pushNat n]` for any non-empty `code`.
- `no_raw_compiles_A78`: in particular no `Raw` compiles to
  `codeOnes7 ++ [.pushNat 0]`, the 78-bit phantom reading of A.
  Column (2) refuses it for a structural reason now, not only by
  the `decide` pin in round 100.

NOT claimed: a full characterisation of the compile image (which
prefixes `code` admit a split `compile a ++ compile b`, i.e. the
decomposition question for the `.add`/`.lt` tails of lane 3 rounds
79–80). Only the last-instruction/root link is proved here; the
split question stays open. No `src/` change, no verifier or
trust-boundary change. All theorems below are case proofs from the
compiler's definition; no `sorry` / `admit`.
-/

namespace AxiomProofs.CompileImage

open AxiomLang AxiomVM
open AxiomProofs.ReceiverSourceCompare

/-- A singleton list equals `l ++ [y]` only when `l` is empty. -/
private theorem singleton_append_eq {α : Type} {l : List α} {x y : α}
    (h : [x] = l ++ [y]) : l = [] ∧ x = y := by
  have hlen : l.length = 0 := by
    have hl := congrArg List.length h
    simp only [List.length_cons, List.length_nil, List.length_append] at hl
    omega
  have hl0 : l = [] := List.eq_nil_of_length_eq_zero hlen
  subst hl0
  simp only [List.nil_append, List.cons.injEq] at h
  exact ⟨rfl, h.1⟩

/-- Two lists ending in a singleton agree exactly when their
    prefixes agree and their last elements agree. -/
private theorem append_singleton_inj {α : Type} {l₁ l₂ : List α} {x y : α}
    (h : l₁ ++ [x] = l₂ ++ [y]) : l₁ = l₂ ∧ x = y := by
  have hlen : l₁.length = l₂.length := by
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact ⟨h1, (List.cons.inj h2).1⟩

/-- The last instruction of a compiled program names its root
    constructor. Every successful clause of `compile` ends in
    exactly one instruction fixed by the root: literals and
    variables are single-instruction programs, `ite` ends in
    `.select`, and each binary operator ends in its own operator
    instruction (with the compiled parts as the prefix). -/
theorem compile_append_last {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {code : List Instr} {i : Instr}, compile e = some (code ++ [i]) →
      (∃ n : Nat, i = .pushNat n ∧ code = []) ∨
      (∃ n : Int, i = .pushInt n ∧ code = []) ∨
      (∃ b : Bool, i = .pushBool b ∧ code = []) ∨
      (∃ x : Var Γ τ, i = .load x.index ∧ code = []) ∨
      (∃ c : Expr Γ .bool, ∃ t e' : Expr Γ τ, i = .select ∧
        ∃ cc ct ce, code = (cc ++ ct) ++ ce ∧ compile c = some cc ∧
          compile t = some ct ∧ compile e' = some ce) ∨
      (∃ a b : Expr Γ .int, i = .add ∧
        ∃ ca cb, code = ca ++ cb ∧ compile a = some ca ∧
          compile b = some cb) ∨
      (∃ a b : Expr Γ .int, i = .sub ∧
        ∃ ca cb, code = ca ++ cb ∧ compile a = some ca ∧
          compile b = some cb) ∨
      (∃ a b : Expr Γ .int, i = .mul ∧
        ∃ ca cb, code = ca ++ cb ∧ compile a = some ca ∧
          compile b = some cb) ∨
      (∃ a b : Expr Γ .int, i = .lt ∧
        ∃ ca cb, code = ca ++ cb ∧ compile a = some ca ∧
          compile b = some cb) ∨
      (∃ a b : Expr Γ .nat, i = .eqNat ∧
        ∃ ca cb, code = ca ++ cb ∧ compile a = some ca ∧
          compile b = some cb) := by
  induction e with
  | litNat n =>
      intro code i h
      simp only [compile, Option.some.injEq] at h
      obtain ⟨hcode, hi⟩ := singleton_append_eq h
      exact Or.inl ⟨n, hi.symm, hcode⟩
  | litInt n =>
      intro code i h
      simp only [compile, Option.some.injEq] at h
      obtain ⟨hcode, hi⟩ := singleton_append_eq h
      exact Or.inr <| Or.inl ⟨n, hi.symm, hcode⟩
  | litBool b =>
      intro code i h
      simp only [compile, Option.some.injEq] at h
      obtain ⟨hcode, hi⟩ := singleton_append_eq h
      exact Or.inr <| Or.inr <| Or.inl ⟨b, hi.symm, hcode⟩
  | var x =>
      intro code i h
      simp only [compile] at h
      split at h
      · simp only [Option.some.injEq] at h
        obtain ⟨hcode, hi⟩ := singleton_append_eq h
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨x, hi.symm, hcode⟩
      · simp at h
  | lam _ => intro _ _ h; simp [compile] at h
  | app _ _ => intro _ _ h; simp [compile] at h
  | ite c t e ihc iht ihe =>
      intro code i h
      simp only [compile] at h
      cases hcc : compile c with
      | none => simp [hcc] at h
      | some cc =>
      cases hct : compile t with
      | none => simp [hcc, hct] at h
      | some ct =>
      cases hce : compile e with
      | none => simp [hcc, hct, hce] at h
      | some ce =>
        simp only [hcc, hct, hce, Option.some.injEq] at h
        obtain ⟨hcode, hi⟩ := append_singleton_inj h
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨c, t, e, hi.symm, cc, ct, ce, hcode.symm, hcc, hct, hce⟩
  | add a b iha ihb =>
      intro code i h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        obtain ⟨hcode, hi⟩ := append_singleton_inj h
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨a, b, hi.symm, ca, cb, hcode.symm, hca, hcb⟩
  | sub a b iha ihb =>
      intro code i h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        obtain ⟨hcode, hi⟩ := append_singleton_inj h
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨a, b, hi.symm, ca, cb, hcode.symm, hca, hcb⟩
  | mul a b iha ihb =>
      intro code i h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        obtain ⟨hcode, hi⟩ := append_singleton_inj h
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨a, b, hi.symm, ca, cb, hcode.symm, hca, hcb⟩
  | lt a b iha ihb =>
      intro code i h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        obtain ⟨hcode, hi⟩ := append_singleton_inj h
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
          ⟨a, b, hi.symm, ca, cb, hcode.symm, hca, hcb⟩
  | eqNat a b iha ihb =>
      intro code i h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        obtain ⟨hcode, hi⟩ := append_singleton_inj h
        exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨a, b, hi.symm, ca, cb, hcode.symm, hca, hcb⟩
  | «repeat» _ _ _ => intro _ _ h; simp [compile] at h

/-- Trailing `.pushNat` pins the program: only a literal compiles
    to a program ending in `.pushNat`, and then it is the whole
    program (empty prefix). -/
theorem compile_append_pushNat {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {code : List Instr} {n : Nat}
    (h : compile e = some (code ++ [.pushNat n])) :
    code = [] := by
  rcases compile_append_last e h with ⟨n', hi, hcode⟩ | h
  · exact hcode
  · rcases h with ⟨n', hi, -⟩ | ⟨b, hi, -⟩ | ⟨x, hi, -⟩ | ⟨c, t, e', hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ <;> simp at hi

/-- No checked source compiles to a program that ends in `.pushNat`
    after a non-empty prefix: the trailing push can only be the
    whole program, a single literal. -/
theorem no_raw_compiles_append_pushNat {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} {n : Nat} (hne : code ≠ []) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [.pushNat n]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    exact hne (compile_append_pushNat e h)

/-- The 78-bit phantom reading of A has no source: no `Raw`
    compiles to `codeOnes7 ++ [.pushNat 0]`. This closes the open
    point left by lane 2 round 84 §1 and lane 1 round 100. -/
theorem no_raw_compiles_A78 {r : Raw} {w : Nat} {τ : Ty} :
    (checkClosedWeighted w τ r).bind compile ≠
      some (codeOnes7 ++ [.pushNat 0]) :=
  no_raw_compiles_append_pushNat (code := codeOnes7) (n := 0) (by decide)

#print axioms compile_append_last
#print axioms compile_append_pushNat
#print axioms no_raw_compiles_append_pushNat
#print axioms no_raw_compiles_A78

end AxiomProofs.CompileImage
