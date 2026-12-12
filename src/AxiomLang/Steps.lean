import AxiomLang.Fuel

/-!
# Total-step budget evaluation (resource semantics, second slice)

`evalFuel` (see `AxiomLang.Fuel`) is a *depth/path* budget: every
subexpression receives `fuel - 1`, so sibling subexpressions each get
nearly the whole budget and the total number of evaluated nodes can
exceed — for balanced trees, exponentially exceed — the fuel number
(lane 3, `spec/ANTITHESIS.md` §I).  A gate that needs to bound total
work cannot use it as a step budget.

This module adds the missing total-step half: `evalSteps` threads a
single remaining budget through the whole evaluation.  Every node
evaluated consumes one unit, siblings are evaluated in sequence
against what is left, a closure body is evaluated against what is
left after the function and argument, and every `repeat` iteration
consumes one unit plus whatever its body consumes.  The remaining
budget is returned as a subtype `{r // r ≤ b}`, so "the budget never
grows" is true by construction, and the consumed amount
`b - r` is an upper bound on the number of nodes evaluated: no
evaluation under budget `b` evaluates more than `b` nodes.

What is proved in `proofs/AxiomProofs/Steps.lean`:

- Soundness transfer: a successful `evalSteps` run at budget `b`
  is a successful `evalFuel` run at fuel `b` with the same value,
  hence (by `evalFuel_sound`) the value is related to the
  denotational result, and at base types *is* the denotational
  result.  The step budget never changes the answer.
- Completeness: every expression has a step budget beyond which
  `evalSteps` succeeds (budget monotonicity with remaining-budget
  offset, plus adequacy of `evalFuel`).  Refusal means "total-work
  budget exceeded", never a different program.
- The entry point `runClosedSteps`: weighted gate, then total-step
  execution under a gate-fixed budget.

Honest limits: a "step" here is one source node (plus one per loop
iteration), not a VM instruction, not wall-clock, and not memory.
Integer arithmetic is still arbitrary-precision `Int`/`Nat`, so one
step can still produce a huge number; intermediate magnitude is not
bounded here.  Connecting this budget to the VM lane's instruction
fuel is not yet done.  See `spec/STATUS.json`.
-/

namespace AxiomLang

mutual

/-- Total-step-budget evaluation.  Budget `0` refuses everything.
Under budget `n + 1` the node itself consumes one unit and its
subexpressions are evaluated in sequence against the remaining
budget: the second sibling only sees what the first left over, and
a closure body only sees what evaluating the function and the
argument left over.  The returned remaining budget is a subtype
proving it does not exceed the starting budget.  Refusal is `none`. -/
def evalSteps : (b : Nat) → Expr Γ τ → VEnv Γ →
    Option (Value τ × {r : Nat // r ≤ b})
  | 0, _, _ => none
  | n + 1, .litNat k, _ => some (.nat k, ⟨n, Nat.le_succ n⟩)
  | n + 1, .litInt k, _ => some (.int k, ⟨n, Nat.le_succ n⟩)
  | n + 1, .litBool k, _ => some (.bool k, ⟨n, Nat.le_succ n⟩)
  | n + 1, .var x, env => some (x.lookupV env, ⟨n, Nat.le_succ n⟩)
  | n + 1, .lam body, env =>
      some (.closure env body, ⟨n, Nat.le_succ n⟩)
  | n + 1, .app f a, env =>
      (evalSteps n f env).bind fun ⟨vf, ⟨b₁, hb₁⟩⟩ =>
      (evalSteps b₁ a env).bind fun ⟨va, ⟨b₂, hb₂⟩⟩ =>
      match vf with
      | .closure env' body =>
          (evalSteps b₂ body (.cons va env')).map
            fun ⟨v, ⟨r, hr⟩⟩ =>
              (v, ⟨r, Nat.le_trans hr (Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n)))⟩)
  | n + 1, .ite c t e, env =>
      (evalSteps n c env).bind fun ⟨vc, ⟨b₁, hb₁⟩⟩ =>
      match vc with
      | .bool true =>
          (evalSteps b₁ t env).map fun ⟨v, ⟨r, hr⟩⟩ =>
            (v, ⟨r, Nat.le_trans hr (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
      | .bool false =>
          (evalSteps b₁ e env).map fun ⟨v, ⟨r, hr⟩⟩ =>
            (v, ⟨r, Nat.le_trans hr (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .add a b, env =>
      (evalSteps n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalSteps b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          some (.int (x + y),
            ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .sub a b, env =>
      (evalSteps n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalSteps b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          some (.int (x - y),
            ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .mul a b, env =>
      (evalSteps n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalSteps b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          some (.int (x * y),
            ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .lt a b, env =>
      (evalSteps n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalSteps b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          some (.bool (decide (x < y)),
            ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .eqNat a b, env =>
      (evalSteps n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalSteps b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .nat x, .nat y =>
          some (.bool (decide (x = y)),
            ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .repeat count step init, env =>
      (evalSteps n count env).bind fun ⟨vc, ⟨b₁, hb₁⟩⟩ =>
      (evalSteps b₁ step env).bind fun ⟨vs, ⟨b₂, hb₂⟩⟩ =>
      (evalSteps b₂ init env).bind fun ⟨vi, ⟨b₃, hb₃⟩⟩ =>
      match vc, vs with
      | .nat k, .closure env' body =>
          (loopSteps body env' k b₃ vi).map fun ⟨v, ⟨r, hr⟩⟩ =>
            (v, ⟨r,
              Nat.le_trans hr (Nat.le_trans hb₃ (Nat.le_trans hb₂
                (Nat.le_trans hb₁ (Nat.le_succ n))))⟩)
termination_by b _ _ => b
decreasing_by all_goals omega

/-- Iterate a closure body `k` times against a total-step budget.
Each iteration consumes one unit plus whatever the body evaluation
consumes, threaded into the remaining iterations: `k` iterations
need a budget of at least `k` plus the bodies' total cost, however
small the written literals were. -/
def loopSteps {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
    (env : VEnv Γ) : (k b : Nat) → Value τ →
    Option (Value τ × {r : Nat // r ≤ b})
  | 0, b, v => some (v, ⟨b, Nat.le_refl b⟩)
  | _ + 1, 0, _ => none
  | k + 1, n + 1, v =>
      (evalSteps n body (.cons v env)).bind fun ⟨v', ⟨b₁, hb₁⟩⟩ =>
      (loopSteps body env k b₁ v').map fun ⟨w, ⟨r, hr⟩⟩ =>
        (w, ⟨r, Nat.le_trans hr (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
termination_by _ b _ => b
decreasing_by all_goals omega

end

/-- Total-step execution entry point: the weighted gate checks the
submission (closed, expected type, weight within the gate-fixed
bound), then the accepted program runs under the gate-fixed
total-step budget.  Refusal (`none`) is either gate rejection or
budget exhaustion. -/
def runClosedSteps (maxWeight budget : Nat) (τ : Ty) (r : Raw) :
    Option (Value τ) :=
  (checkClosedWeighted maxWeight τ r).bind fun e =>
    (evalSteps budget e .nil).map Prod.fst

/-- Total-step execution with an output magnitude cap: the gate
fixes weight, total-step budget and cap together, so one entry
point bounds total source-node work *and* the returned base
value's magnitude.  Honest limit, unchanged: the cap checks the
returned value only; intermediate magnitudes (repeated squaring)
are still unbounded, and closures carry no magnitude here. -/
def runClosedStepsCapped (maxWeight budget cap : Nat) (τ : Ty)
    (r : Raw) : Option (Value τ) :=
  (runClosedSteps maxWeight budget τ r).bind fun v =>
    match v.magnitude with
    | some mag => if mag ≤ cap then some v else none
    | none => some v

end AxiomLang
