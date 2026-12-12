import AxiomLang.Core

/-!
# Untyped surface syntax and type checker (Proof Gate front-end, first slice)

`Raw` is what an untrusted author (human or agent) submits: no type
indices, variables are plain de Bruijn indices, ill-typed and
out-of-scope programs are representable.  `infer` is the checker: it
either rejects (`none`) or returns a type together with an intrinsically
typed `Expr`.  Because the output is an `Expr Γ τ`, "accepted implies
well-typed" is by construction; the non-trivial, separately proved
property is fidelity: erasing the accepted `Expr` back to `Raw`
reproduces the submitted program exactly (`infer_erase` in
`proofs/AxiomProofs/Checker.lean`), i.e. the checker does not silently
rewrite the program it accepted.

Not covered here (see `spec/STATUS.json`): parsing text into `Raw`,
completeness of `infer` w.r.t. a declarative typing relation, resource
bounds, capabilities.  Lambda binders carry a domain type annotation;
without it inference for this language would need unification, which is
deliberately out of the Complexity Budget for this slice.
-/

namespace AxiomLang

/-- Untyped surface syntax. Ill-typed programs are representable. -/
inductive Raw where
  | litNat (n : Nat)
  | litInt (n : Int)
  | litBool (b : Bool)
  | var (i : Nat)
  | lam (dom : Ty) (body : Raw)
  | app (f a : Raw)
  | ite (c t e : Raw)
  | add (a b : Raw)
  | sub (a b : Raw)
  | mul (a b : Raw)
  | lt (a b : Raw)
  | eqNat (a b : Raw)
  | repeat (count step init : Raw)
deriving DecidableEq, Repr

/-- Erase a typed expression to surface syntax (variables to indices). -/
def Var.index : Var Γ τ → Nat
  | .zero => 0
  | .succ x => x.index + 1

def Expr.erase : Expr Γ τ → Raw
  | .litNat n => .litNat n
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .var x => .var x.index
  | @Expr.lam _ σ _ body => .lam σ body.erase
  | .app f a => .app f.erase a.erase
  | .ite c t e => .ite c.erase t.erase e.erase
  | .add a b => .add a.erase b.erase
  | .sub a b => .sub a.erase b.erase
  | .mul a b => .mul a.erase b.erase
  | .lt a b => .lt a.erase b.erase
  | .eqNat a b => .eqNat a.erase b.erase
  | .repeat count step init => .repeat count.erase step.erase init.erase

/-- Look up a de Bruijn index in a context. -/
def lookupVar : (Γ : List Ty) → Nat → Option (Σ τ, Var Γ τ)
  | [], _ => none
  | τ :: _, 0 => some ⟨τ, .zero⟩
  | _ :: Γ, n + 1 => (lookupVar Γ n).map fun ⟨τ, v⟩ => ⟨τ, .succ v⟩

/-- Cast a typed expression along a type equality (checker-internal). -/
def castExpr {Γ : List Ty} {τ σ : Ty} (h : τ = σ) (e : Expr Γ τ) :
    Expr Γ σ :=
  h ▸ e

theorem erase_castExpr {Γ : List Ty} {τ σ : Ty} (h : τ = σ)
    (e : Expr Γ τ) : (castExpr h e).erase = e.erase := by
  cases h; rfl

/-- Require an inferred result to have a specific type. -/
def expect {Γ : List Ty} (τ : Ty) :
    Option (Σ σ, Expr Γ σ) → Option (Expr Γ τ)
  | none => none
  | some ⟨σ, e⟩ => if h : σ = τ then some (castExpr h e) else none

/-- The type checker / elaborator. Total structural recursion on `Raw`:
checking itself always terminates, whatever the untrusted input. -/
def infer (Γ : List Ty) : Raw → Option (Σ τ, Expr Γ τ)
  | .litNat n => some ⟨.nat, .litNat n⟩
  | .litInt n => some ⟨.int, .litInt n⟩
  | .litBool b => some ⟨.bool, .litBool b⟩
  | .var i => (lookupVar Γ i).map fun ⟨τ, v⟩ => ⟨τ, .var v⟩
  | .lam dom body =>
      (infer (dom :: Γ) body).map fun ⟨τ, e⟩ => ⟨.arrow dom τ, .lam e⟩
  | .app f a => do
      let ⟨τf, f'⟩ ← infer Γ f
      match τf, f' with
      | .arrow σ τ, f' =>
          let a' ← expect σ (infer Γ a)
          return ⟨τ, .app f' a'⟩
      | _, _ => none
  | .ite c t e => do
      let c' ← expect .bool (infer Γ c)
      let ⟨τ, t'⟩ ← infer Γ t
      let e' ← expect τ (infer Γ e)
      return ⟨τ, .ite c' t' e'⟩
  | .add a b => do
      let a' ← expect .int (infer Γ a)
      let b' ← expect .int (infer Γ b)
      return ⟨.int, .add a' b'⟩
  | .sub a b => do
      let a' ← expect .int (infer Γ a)
      let b' ← expect .int (infer Γ b)
      return ⟨.int, .sub a' b'⟩
  | .mul a b => do
      let a' ← expect .int (infer Γ a)
      let b' ← expect .int (infer Γ b)
      return ⟨.int, .mul a' b'⟩
  | .lt a b => do
      let a' ← expect .int (infer Γ a)
      let b' ← expect .int (infer Γ b)
      return ⟨.bool, .lt a' b'⟩
  | .eqNat a b => do
      let a' ← expect .nat (infer Γ a)
      let b' ← expect .nat (infer Γ b)
      return ⟨.bool, .eqNat a' b'⟩
  | .repeat count step init => do
      let count' ← expect .nat (infer Γ count)
      let ⟨τ, init'⟩ ← infer Γ init
      let step' ← expect (.arrow τ τ) (infer Γ step)
      return ⟨τ, .repeat count' step' init'⟩

end AxiomLang
