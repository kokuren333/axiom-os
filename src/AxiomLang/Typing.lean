import AxiomLang.Surface

/-!
# Declarative typing relation for `Raw` (specification, M1 third slice)

`HasType Γ r τ` is the declarative specification of what it means for
an untrusted raw program `r` to have type `τ` in context `Γ`.  It is
deliberately defined independently of the checker `infer`: no clause
mentions `infer`, `lookupVar`, or `expect`.  Variables are resolved by
list indexing (`Γ[i]?`), not by the checker's `lookupVar`, so the
soundness/completeness theorems in
`proofs/AxiomProofs/Completeness.lean` relate two genuinely separate
definitions instead of restating the implementation.

Lambda binders carry a domain annotation (as in `Raw`), so this
relation is syntax-directed: at most one type per program in a given
context is expected, although uniqueness is not separately proved here
(it follows from completeness + the checker's determinism, which is
also not stated as a theorem yet — see `spec/STATUS.json`).
-/

namespace AxiomLang

/-- Declarative typing judgement for raw programs. -/
inductive HasType : List Ty → Raw → Ty → Prop where
  | litNat {Γ : List Ty} (n : Nat) : HasType Γ (.litNat n) .nat
  | litInt {Γ : List Ty} (n : Int) : HasType Γ (.litInt n) .int
  | litBool {Γ : List Ty} (b : Bool) : HasType Γ (.litBool b) .bool
  | var {Γ : List Ty} {i : Nat} {τ : Ty} :
      Γ[i]? = some τ → HasType Γ (.var i) τ
  | lam {Γ : List Ty} {σ τ : Ty} {body : Raw} :
      HasType (σ :: Γ) body τ → HasType Γ (.lam σ body) (.arrow σ τ)
  | app {Γ : List Ty} {σ τ : Ty} {f a : Raw} :
      HasType Γ f (.arrow σ τ) → HasType Γ a σ → HasType Γ (.app f a) τ
  | ite {Γ : List Ty} {τ : Ty} {c t e : Raw} :
      HasType Γ c .bool → HasType Γ t τ → HasType Γ e τ →
      HasType Γ (.ite c t e) τ
  | add {Γ : List Ty} {a b : Raw} :
      HasType Γ a .int → HasType Γ b .int → HasType Γ (.add a b) .int
  | sub {Γ : List Ty} {a b : Raw} :
      HasType Γ a .int → HasType Γ b .int → HasType Γ (.sub a b) .int
  | mul {Γ : List Ty} {a b : Raw} :
      HasType Γ a .int → HasType Γ b .int → HasType Γ (.mul a b) .int
  | lt {Γ : List Ty} {a b : Raw} :
      HasType Γ a .int → HasType Γ b .int → HasType Γ (.lt a b) .bool
  | eqNat {Γ : List Ty} {a b : Raw} :
      HasType Γ a .nat → HasType Γ b .nat → HasType Γ (.eqNat a b) .bool
  | «repeat» {Γ : List Ty} {τ : Ty} {count step init : Raw} :
      HasType Γ count .nat → HasType Γ step (.arrow τ τ) →
      HasType Γ init τ → HasType Γ (.repeat count step init) τ

end AxiomLang
