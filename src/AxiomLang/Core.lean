/-!
# AxiomLang core (M1, first slice)

Intrinsically typed (well-typed by construction) minimal language.

Design choice, stated plainly: syntax is indexed by its type and by the
typing context, so an ill-typed program is not representable as an
`Expr` at all.  Type safety for this slice is therefore by construction,
not a progress/preservation theorem over an untyped syntax.  The price
is also plain: there is not yet an untyped surface syntax, a parser, or
a Proof Gate that elaborates untrusted source into `Expr`.  Those are
unverified / not yet built (see `spec/STATUS.json`); nothing here
claims otherwise.

Features: natural numbers (loop counts), integers, booleans, functions,
conditionals, integer arithmetic/comparison, and a bounded loop
(`repeat`) whose iteration count is a natural number.  There is no
general recursion, no mutation, no I/O, and no capability in this
slice, so evaluation is a total structural recursion.
-/

namespace AxiomLang

/-- Types of the minimal language. -/
inductive Ty where
  | nat
  | int
  | bool
  | arrow (dom cod : Ty)
deriving DecidableEq, Repr

/-- Denotation of a type as a Lean type. -/
@[reducible] def Ty.denote : Ty → Type
  | .nat => Nat
  | .int => Int
  | .bool => Bool
  | .arrow dom cod => dom.denote → cod.denote

/-- De Bruijn variable, typed by its context. -/
inductive Var : List Ty → Ty → Type where
  | zero {Γ : List Ty} {τ : Ty} : Var (τ :: Γ) τ
  | succ {Γ : List Ty} {τ σ : Ty} : Var Γ τ → Var (σ :: Γ) τ

/-- Typed environment matching a context. -/
inductive Env : List Ty → Type where
  | nil : Env []
  | cons {Γ : List Ty} {τ : Ty} : τ.denote → Env Γ → Env (τ :: Γ)

def Var.lookup : Var Γ τ → Env Γ → τ.denote
  | .zero, .cons v _ => v
  | .succ x, .cons _ env => x.lookup env

/-- Well-typed expressions, indexed by context and result type. -/
inductive Expr : List Ty → Ty → Type where
  | litNat {Γ : List Ty} (n : Nat) : Expr Γ .nat
  | litInt {Γ : List Ty} (n : Int) : Expr Γ .int
  | litBool {Γ : List Ty} (b : Bool) : Expr Γ .bool
  | var {Γ : List Ty} {τ : Ty} (x : Var Γ τ) : Expr Γ τ
  | lam {Γ : List Ty} {σ τ : Ty} (body : Expr (σ :: Γ) τ) :
      Expr Γ (.arrow σ τ)
  | app {Γ : List Ty} {σ τ : Ty}
      (f : Expr Γ (.arrow σ τ)) (a : Expr Γ σ) : Expr Γ τ
  | ite {Γ : List Ty} {τ : Ty}
      (c : Expr Γ .bool) (t e : Expr Γ τ) : Expr Γ τ
  | add {Γ : List Ty} (a b : Expr Γ .int) : Expr Γ .int
  | sub {Γ : List Ty} (a b : Expr Γ .int) : Expr Γ .int
  | mul {Γ : List Ty} (a b : Expr Γ .int) : Expr Γ .int
  | lt {Γ : List Ty} (a b : Expr Γ .int) : Expr Γ .bool
  | eqNat {Γ : List Ty} (a b : Expr Γ .nat) : Expr Γ .bool
  /-- Bounded loop: apply `step` exactly `count` times to `init`.
      The count is a natural number, so the loop cannot diverge. -/
  | repeat {Γ : List Ty} {τ : Ty}
      (count : Expr Γ .nat) (step : Expr Γ (.arrow τ τ))
      (init : Expr Γ τ) : Expr Γ τ

/-- Iterate a function a natural-number of times. -/
def iterate {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => iterate n f (f x)

/-- Denotational semantics.  Total by structural recursion: this is the
termination argument for this slice, checked by Lean's kernel /
termination checker, with no `sorry` and no added axioms. -/
def Expr.eval : Expr Γ τ → Env Γ → τ.denote
  | .litNat n, _ => n
  | .litInt n, _ => n
  | .litBool b, _ => b
  | .var x, env => x.lookup env
  | .lam body, env => fun v => body.eval (.cons v env)
  | .app f a, env => (f.eval env) (a.eval env)
  | .ite c t e, env => match c.eval env with | true => t.eval env | false => e.eval env
  | .add a b, env => a.eval env + b.eval env
  | .sub a b, env => a.eval env - b.eval env
  | .mul a b, env => a.eval env * b.eval env
  | .lt a b, env => decide (a.eval env < b.eval env)
  | .eqNat a b, env => decide (a.eval env = b.eval env)
  | .repeat count step init, env =>
      iterate (count.eval env) (step.eval env) (init.eval env)

end AxiomLang
