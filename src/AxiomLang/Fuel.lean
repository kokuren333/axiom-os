import AxiomLang.Entry

/-!
# Fuel-bounded evaluation (resource semantics, first slice)

The weighted gate (`checkClosedWeighted`) bounds what is *written*:
node count and every written natural-number literal.  It does not
bound what is *computed*: a nested `repeat` can manufacture an
enormous iteration count from small literals, and the denotational
`Expr.eval` will happily iterate that many times.  Termination is
proved, but termination is not a resource bound.

This module adds the missing execution-time half: a fuel-bounded
evaluator `evalFuel`.  Every expression node consumes one unit of
fuel, and every `repeat` iteration consumes one unit, so a
gate-fixed fuel budget bounds the evaluation *depth* before refusing
(`none`) instead of running on.  It is not a total-step budget:
each subexpression receives `fuel - 1`, so sibling subexpressions
each get nearly the whole budget and total evaluated nodes can
exceed (for balanced trees, exponentially exceed) the fuel number.
`repeat` iterations are the exception: they decrement sequentially,
so an iteration count above the fuel is refused.  Values are first-class closures (`Value`), not Lean functions,
so applying a function also goes through the fuel accounting: there
is no path where a returned Lean function evaluates a body for free.

What is proved in `proofs/AxiomProofs/Fuel.lean`:

- Soundness: if `evalFuel` produces a value, that value is related
  (`Value.Rel`) to the denotational `Expr.eval` result; at base
  types (nat/int/bool) the produced value *is* the denotational
  result.  Fuel never changes the answer.
- Completeness / eventual success: for every expression and related
  environment there is a fuel bound beyond which `evalFuel` always
  succeeds with a related value.  So fuel is purely a resource
  limit, not a semantic restriction: any accepted program runs to
  its denotational result once the gate grants enough fuel, and
  refusal at a given fuel means "budget exceeded", never "different
  program".

Honest limits: fuel here is a depth-like budget in *this*
semantics, not a total-step, wall-clock or memory bound, and not
the VM lane's instruction fuel (different unit; the VM currently
compiles both `ite` branches plus `select`).  Integer arithmetic is
on arbitrary-precision `Int`/`Nat`, so a single step can still
produce a huge number (value-size costing is not modelled here).
Connecting this fuel to the VM lane's compiled-code budget is not
yet done.  See `spec/STATUS.json`.
-/

namespace AxiomLang

mutual

/-- Runtime values.  Functions are closures capturing their
environment, so applying one re-enters the fuel-bounded evaluator
instead of calling an unaccounted Lean function. -/
inductive Value : Ty → Type where
  | nat (n : Nat) : Value .nat
  | int (n : Int) : Value .int
  | bool (b : Bool) : Value .bool
  | closure {Γ : List Ty} {σ τ : Ty}
      (env : VEnv Γ) (body : Expr (σ :: Γ) τ) : Value (.arrow σ τ)

/-- Runtime environment: a value for every variable in scope. -/
inductive VEnv : List Ty → Type where
  | nil : VEnv []
  | cons {Γ : List Ty} {τ : Ty} : Value τ → VEnv Γ → VEnv (τ :: Γ)

end

/-- Look up a variable in a runtime environment. -/
def Var.lookupV : Var Γ τ → VEnv Γ → Value τ
  | .zero, .cons v _ => v
  | .succ x, .cons _ env => x.lookupV env

mutual

/-- Fuel-bounded evaluation.  Fuel `0` refuses everything; each
node evaluated under fuel `n + 1` evaluates its subexpressions (and,
for `app`/`repeat`, closure bodies) under fuel `n`, and each
`repeat` iteration additionally decrements the fuel available to
the remaining iterations (see `loopFuel`).  Refusal is `none`:
the evaluator never partially runs a program it cannot finish
within budget, and never produces a value the denotational
semantics would not (proved in `proofs/AxiomProofs/Fuel.lean`). -/
def evalFuel : Nat → Expr Γ τ → VEnv Γ → Option (Value τ)
  | 0, _, _ => none
  | _ + 1, .litNat n, _ => some (.nat n)
  | _ + 1, .litInt n, _ => some (.int n)
  | _ + 1, .litBool b, _ => some (.bool b)
  | _ + 1, .var x, env => some (x.lookupV env)
  | _ + 1, .lam body, env => some (.closure env body)
  | n + 1, .app f a, env =>
      (evalFuel n f env).bind fun vf =>
      (evalFuel n a env).bind fun va =>
      match vf with
      | .closure env' body => evalFuel n body (.cons va env')
  | n + 1, .ite c t e, env =>
      (evalFuel n c env).bind fun vc =>
      match vc with
      | .bool true => evalFuel n t env
      | .bool false => evalFuel n e env
  | n + 1, .add a b, env =>
      (evalFuel n a env).bind fun va =>
      (evalFuel n b env).bind fun vb =>
      match va, vb with
      | .int x, .int y => some (.int (x + y))
  | n + 1, .sub a b, env =>
      (evalFuel n a env).bind fun va =>
      (evalFuel n b env).bind fun vb =>
      match va, vb with
      | .int x, .int y => some (.int (x - y))
  | n + 1, .mul a b, env =>
      (evalFuel n a env).bind fun va =>
      (evalFuel n b env).bind fun vb =>
      match va, vb with
      | .int x, .int y => some (.int (x * y))
  | n + 1, .lt a b, env =>
      (evalFuel n a env).bind fun va =>
      (evalFuel n b env).bind fun vb =>
      match va, vb with
      | .int x, .int y => some (.bool (decide (x < y)))
  | n + 1, .eqNat a b, env =>
      (evalFuel n a env).bind fun va =>
      (evalFuel n b env).bind fun vb =>
      match va, vb with
      | .nat x, .nat y => some (.bool (decide (x = y)))
  | n + 1, .repeat count step init, env =>
      (evalFuel n count env).bind fun vc =>
      (evalFuel n step env).bind fun vs =>
      (evalFuel n init env).bind fun vi =>
      match vc, vs with
      | .nat k, .closure env' body => loopFuel body env' k n vi
termination_by fuel _ _ => fuel

/-- Iterate a closure body `k` times under a fuel budget.  Each
iteration consumes one unit of the fuel available to the rest, so
`k` iterations need fuel at least `k` (plus whatever each body
evaluation needs): a computed count larger than the budget is
refused, however small the written literals were. -/
def loopFuel {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
    (env : VEnv Γ) : Nat → Nat → Value τ → Option (Value τ)
  | 0, _, v => some v
  | _ + 1, 0, _ => none
  | k + 1, n + 1, v =>
      (evalFuel n body (.cons v env)).bind fun v' =>
      loopFuel body env k n v'
termination_by _ fuel _ => fuel

end

/-- Logical relation between a runtime value and the denotational
value it stands for.  At base types this is equality.  At function
type a closure is related to a Lean function when, for every
related argument, (a) any fuel-bounded run of its body that
succeeds produces a related result (soundness), and (b) some fuel
bound suffices for the body to succeed with a related result
(completeness).  Both halves are needed: (a) alone would let a
closure that never runs be related to anything, and (b) alone
would not constrain runs at other fuel bounds. -/
def Value.Rel : (τ : Ty) → Value τ → τ.denote → Prop
  | .nat, .nat n, x => x = n
  | .int, .int n, x => x = n
  | .bool, .bool b, x => x = b
  | .arrow σ τ, .closure env body, f =>
      ∀ (va : Value σ) (x : σ.denote), Value.Rel σ va x →
        (∀ (fuel : Nat) (v : Value τ),
          evalFuel fuel body (.cons va env) = some v →
          Value.Rel τ v (f x)) ∧
        (∃ (fuel : Nat) (v : Value τ),
          (∀ m : Nat, fuel ≤ m →
            evalFuel m body (.cons va env) = some v) ∧
          Value.Rel τ v (f x))

/-- Environments are related pointwise. -/
inductive VEnv.Rel : VEnv Γ → Env Γ → Prop where
  | nil : VEnv.Rel .nil .nil
  | cons {Γ : List Ty} {τ : Ty} {v : Value τ} {x : τ.denote}
      {env : VEnv Γ} {envD : Env Γ} :
      Value.Rel τ v x → VEnv.Rel env envD →
      VEnv.Rel (.cons v env) (.cons x envD)

/-- Fuel-bounded execution entry point: the weighted gate checks the
submission (closed, expected type, weight within the gate-fixed
bound), then the accepted program runs under the gate-fixed fuel
budget.  This is the entry point a gate that fixed both bounds
must call; `runClosedWeighted` alone would run the accepted
program with no depth budget.  Refusal (`none`) is either gate
rejection or fuel exhaustion; the two are distinguished by the
theorems in `proofs/AxiomProofs/Fuel.lean`. -/
def runClosedFuel (maxWeight fuel : Nat) (τ : Ty) (r : Raw) :
    Option (Value τ) :=
  (checkClosedWeighted maxWeight τ r).bind fun e =>
    evalFuel fuel e .nil

/-- Magnitude of a base value, for an output cap.  Booleans have
magnitude `0`; closures have no magnitude (`none`) and are never
capped by this gate. -/
def Value.magnitude : Value τ → Option Nat
  | .nat n => some n
  | .int n => some n.natAbs
  | .bool _ => some 0
  | .closure _ _ => none

/-- Output-capped execution entry: `runClosedFuel`, plus refusal
when the produced base value's magnitude exceeds the gate-fixed
`cap`.  Closures are not capped (they carry no magnitude here).
This bounds the returned value only, not intermediate magnitudes
computed on the way to it: repeated squaring can still make an
intermediate value doubly exponential in the fuel depth.
That intermediate-value problem is not solved here. -/
def runClosedFuelCapped (maxWeight fuel cap : Nat) (τ : Ty)
    (r : Raw) : Option (Value τ) :=
  (runClosedFuel maxWeight fuel τ r).bind fun v =>
    match v.magnitude with
    | some mag => if mag ≤ cap then some v else none
    | none => some v

end AxiomLang
