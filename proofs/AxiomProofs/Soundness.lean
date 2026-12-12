import AxiomLang.Core

/-!
# Soundness statements for the M1 first slice

Honesty note: because `Expr` is intrinsically typed, several
statements below hold by construction / definitional unfolding.
They are recorded as theorems so the claim surface is explicit and
machine-checked, not because they are deep.  What they do NOT cover:
untyped source, parsing, elaboration (the future Proof Gate), a VM,
resource bounds, capabilities, or any OS property.  See
`spec/STATUS.json`.
-/

namespace AxiomLang

/-- Type safety, by construction: every well-typed expression in a
matching environment evaluates to a value of its denoted type.
There is no stuck state to rule out in this denotational semantics. -/
theorem eval_type_safe {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) (env : Env Γ) : ∃ v : τ.denote, e.eval env = v :=
  ⟨e.eval env, rfl⟩

/-- Determinism: evaluation is a function, so results are unique. -/
theorem eval_deterministic {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) (env : Env Γ) {v w : τ.denote}
    (hv : e.eval env = v) (hw : e.eval env = w) : v = w :=
  hv.symm.trans hw

/-- Bounded loop, zero iterations. -/
theorem iterate_zero {α : Type} (f : α → α) (x : α) :
    iterate 0 f x = x := rfl

/-- Bounded loop, successor iterations (one step, then the rest). -/
theorem iterate_succ {α : Type} (n : Nat) (f : α → α) (x : α) :
    iterate (n + 1) f x = iterate n f (f x) := rfl

/-- A `repeat` with a literal zero count is the initial value,
whatever the step function is. -/
theorem repeat_zero {Γ : List Ty} {τ : Ty}
    (step : Expr Γ (.arrow τ τ)) (init : Expr Γ τ) (env : Env Γ) :
    (Expr.repeat (.litNat 0) step init).eval env = init.eval env := rfl

/-- Conditional with a literal `true` condition selects the then-branch. -/
theorem ite_true {Γ : List Ty} {τ : Ty}
    (t e : Expr Γ τ) (env : Env Γ) :
    (Expr.ite (.litBool true) t e).eval env = t.eval env := rfl

/-- Beta: applying a lambda is evaluating its body in the extended env. -/
theorem beta {Γ : List Ty} {σ τ : Ty}
    (body : Expr (σ :: Γ) τ) (a : Expr Γ σ) (env : Env Γ) :
    (Expr.app (.lam body) a).eval env =
      body.eval (.cons (a.eval env) env) := rfl

end AxiomLang

-- Axiom audit: these must depend on no axioms beyond Lean's standard
-- ones (propext / Classical.choice / Quot.sound), and in particular
-- not on `sorryAx`.  Output is checked in the verification log.
#print axioms AxiomLang.eval_type_safe
#print axioms AxiomLang.eval_deterministic
#print axioms AxiomLang.repeat_zero
