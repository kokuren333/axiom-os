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

/-- Loop splitting: `m + n` iterations are `m` iterations followed
by `n` more.  This is the algebra a future VM loop compilation
(Lane 2) and any resource accounting over `repeat` need: a bounded
loop can be decomposed at any point without changing its result. -/
theorem iterate_add {α : Type} (m n : Nat) (f : α → α) (x : α) :
    iterate (m + n) f x = iterate n f (iterate m f x) := by
  induction m generalizing x with
  | zero => simp [iterate]
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 from by omega]
      exact ih (f x)

/-- One more iteration can be taken at the end instead of the
beginning: the step function commutes with its own iteration. -/
theorem iterate_succ_right {α : Type} (n : Nat) (f : α → α) (x : α) :
    iterate (n + 1) f x = f (iterate n f x) := by
  rw [iterate_add n 1 f x]
  rfl

/-- A `repeat` with a literal `m + n` count equals two consecutive
`repeat`s of counts `m` then `n`, same step function. -/
theorem repeat_add {Γ : List Ty} {τ : Ty} (m n : Nat)
    (step : Expr Γ (.arrow τ τ)) (init : Expr Γ τ) (env : Env Γ) :
    (Expr.repeat (.litNat (m + n)) step init).eval env =
      (Expr.repeat (.litNat n) step
        (Expr.repeat (.litNat m) step init)).eval env := by
  show iterate (m + n) (step.eval env) (init.eval env) =
    iterate n (step.eval env) (iterate m (step.eval env) (init.eval env))
  exact iterate_add m n (step.eval env) (init.eval env)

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
#print axioms AxiomLang.iterate_add
#print axioms AxiomLang.iterate_succ_right
#print axioms AxiomLang.repeat_add
