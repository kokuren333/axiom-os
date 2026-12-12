import AxiomLang.Steps

/-!
# Intermediate-magnitude-bounded evaluation (resource semantics)

`runClosedStepsCapped` caps only the *returned* value: repeated
squaring can still build a doubly-exponential intermediate before
the cap ever sees it (lane 3, `spec/ANTITHESIS.md` §L: a step
budget of 44 already yields `2^1024`).  This module closes that
gap at the source level: `evalBounded` is `evalSteps` (same
total-step budget threading) plus a magnitude check at every
value-production point — literals, variable lookup, arithmetic
results, and the loop accumulator at entry and after every
iteration.  A value whose base magnitude (`Value.magnitude`:
nat value, int `natAbs`, bool `0`; closures have none) exceeds
the gate-fixed `cap` refuses the whole run at the moment it is
produced, so no later step ever consumes an over-cap base value.

Consequences, proved in `proofs/AxiomProofs/Bounded.lean`:

- Soundness transfer: success under `(budget, cap)` is success
  of `evalSteps` at the same budget with the same value and
  remaining budget; the cap never changes the answer.
- The produced value's magnitude is within `cap`.
- Completeness in the cap: every successful `evalSteps` run
  succeeds under some cap, so refusal is a cap statement, never
  a semantic one.
- Cap monotonicity: success at `cap` is success at every larger
  cap with the same value and remaining budget.
- Budget monotonicity: granting `d` extra budget at the same cap
  preserves the value and adds exactly `d` to the remaining
  budget, so `runClosedStepsBounded` is monotone in both gate
  parameters (budget and cap).

Arithmetic is pre-checked (`checkedAdd` / `checkedSub` /
`checkedMul`): each result is only formed in the branch where
its magnitude is already known to be within `cap`, so a refused
operation never materialises an over-cap result (previously
multiplication could materialise `cap * cap`, addition and
subtraction `2 * cap`, before refusal).  The pre-checks decide
from operand signs and magnitudes only.
Closures carry no magnitude:
a captured environment is only checked when its values are
looked up or produced.  This is a source-level bound, not a
VM-memory, heap, or wall-clock bound, and it is not yet
connected to the VM lane's instruction fuel.
-/

namespace AxiomLang

/-- Refuse a produced base value whose magnitude exceeds `cap`.
Closures (no magnitude) always pass; their captured values are
checked when looked up or produced inside the body. -/
def checkMagnitude (cap : Nat) (v : Value τ) : Option (Value τ) :=
  match v.magnitude with
  | some mag => if mag ≤ cap then some v else none
  | none => some v

/-- Magnitude-capped multiplication, decided *before* forming
the product: for `y ≠ 0`, `x.natAbs ≤ cap / y.natAbs` holds iff
`(x * y).natAbs ≤ cap` (proved as
`checkedMul_eq_checkMagnitude`), so `x * y` is evaluated only in
the branch where its magnitude is within `cap`.  A refused
multiplication therefore never materialises an over-cap product
(the previous post-check could materialise up to `cap * cap`).
The zero case avoids the degenerate `cap / 0 = 0` division. -/
def checkedMul (cap : Nat) (x y : Int) : Option (Value .int) :=
  if y = 0 then some (.int 0)
  else if x.natAbs ≤ cap / y.natAbs then some (.int (x * y))
  else none

/-- Magnitude-capped addition, decided *before* forming the
sum, from operand signs and magnitudes only: same-sign operands
add magnitudes (checked against `cap` by subtraction, so no
over-cap sum of magnitudes is formed either); opposite-sign
operands subtract magnitudes, and the truncated differences are
bounded by the operand magnitudes themselves.  `x + y` is
evaluated only in the branch where its magnitude is within
`cap` (proved as `checkedAdd_eq_checkMagnitude`), so a refused
addition never materialises an over-cap sum (the previous
post-check could materialise up to `2 * cap`). -/
def checkedAdd (cap : Nat) (x y : Int) : Option (Value .int) :=
  if (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) then
    if y.natAbs ≤ cap ∧ x.natAbs ≤ cap - y.natAbs then
      some (.int (x + y))
    else none
  else if x.natAbs - y.natAbs ≤ cap ∧ y.natAbs - x.natAbs ≤ cap then
    some (.int (x + y))
  else none

/-- Magnitude-capped subtraction via `checkedAdd` on the
negated operand (same magnitude as `y`): `x - y` is formed
only where its magnitude is within `cap` (proved as
`checkedSub_eq_checkMagnitude`). -/
def checkedSub (cap : Nat) (x y : Int) : Option (Value .int) :=
  checkedAdd cap x (-y)

mutual

/-- Total-step-budget evaluation with an intermediate magnitude
cap.  Identical budget threading to `evalSteps`; additionally,
every produced base value must satisfy `checkMagnitude cap`. -/
def evalBounded (cap : Nat) : (b : Nat) → Expr Γ τ → VEnv Γ →
    Option (Value τ × {r : Nat // r ≤ b})
  | 0, _, _ => none
  | n + 1, .litNat k, _ =>
      (checkMagnitude cap (.nat k)).map
        fun v => (v, ⟨n, Nat.le_succ n⟩)
  | n + 1, .litInt k, _ =>
      (checkMagnitude cap (.int k)).map
        fun v => (v, ⟨n, Nat.le_succ n⟩)
  | n + 1, .litBool k, _ =>
      (checkMagnitude cap (.bool k)).map
        fun v => (v, ⟨n, Nat.le_succ n⟩)
  | n + 1, .var x, env =>
      (checkMagnitude cap (x.lookupV env)).map
        fun v => (v, ⟨n, Nat.le_succ n⟩)
  | n + 1, .lam body, env =>
      some (.closure env body, ⟨n, Nat.le_succ n⟩)
  | n + 1, .app f a, env =>
      (evalBounded cap n f env).bind fun ⟨vf, ⟨b₁, hb₁⟩⟩ =>
      (evalBounded cap b₁ a env).bind fun ⟨va, ⟨b₂, hb₂⟩⟩ =>
      match vf with
      | .closure env' body =>
          (evalBounded cap b₂ body (.cons va env')).map
            fun ⟨v, ⟨r, hr⟩⟩ =>
              (v, ⟨r, Nat.le_trans hr (Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n)))⟩)
  | n + 1, .ite c t e, env =>
      (evalBounded cap n c env).bind fun ⟨vc, ⟨b₁, hb₁⟩⟩ =>
      match vc with
      | .bool true =>
          (evalBounded cap b₁ t env).map fun ⟨v, ⟨r, hr⟩⟩ =>
            (v, ⟨r, Nat.le_trans hr (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
      | .bool false =>
          (evalBounded cap b₁ e env).map fun ⟨v, ⟨r, hr⟩⟩ =>
            (v, ⟨r, Nat.le_trans hr (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .add a b, env =>
      (evalBounded cap n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalBounded cap b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          (checkedAdd cap x y).map fun v =>
            (v, ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .sub a b, env =>
      (evalBounded cap n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalBounded cap b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          (checkedSub cap x y).map fun v =>
            (v, ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .mul a b, env =>
      (evalBounded cap n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalBounded cap b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          (checkedMul cap x y).map fun v =>
            (v, ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .lt a b, env =>
      (evalBounded cap n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalBounded cap b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .int x, .int y =>
          some (.bool (decide (x < y)),
            ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .eqNat a b, env =>
      (evalBounded cap n a env).bind fun ⟨va, ⟨b₁, hb₁⟩⟩ =>
      (evalBounded cap b₁ b env).bind fun ⟨vb, ⟨b₂, hb₂⟩⟩ =>
      match va, vb with
      | .nat x, .nat y =>
          some (.bool (decide (x = y)),
            ⟨b₂, Nat.le_trans hb₂ (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
  | n + 1, .repeat count step init, env =>
      (evalBounded cap n count env).bind fun ⟨vc, ⟨b₁, hb₁⟩⟩ =>
      (evalBounded cap b₁ step env).bind fun ⟨vs, ⟨b₂, hb₂⟩⟩ =>
      (evalBounded cap b₂ init env).bind fun ⟨vi, ⟨b₃, hb₃⟩⟩ =>
      match vc, vs with
      | .nat k, .closure env' body =>
          (loopBounded cap body env' k b₃ vi).map fun ⟨v, ⟨r, hr⟩⟩ =>
            (v, ⟨r,
              Nat.le_trans hr (Nat.le_trans hb₃ (Nat.le_trans hb₂
                (Nat.le_trans hb₁ (Nat.le_succ n))))⟩)
termination_by b _ _ => b
decreasing_by all_goals omega

/-- Loop half of `evalBounded`: the accumulator is magnitude-
checked at entry (even for zero iterations) and the body result
is checked by `evalBounded` after every iteration, so a
repeated-squaring loop is refused at the first over-cap
accumulator instead of running to a huge final value. -/
def loopBounded (cap : Nat) {Γ : List Ty} {τ : Ty}
    (body : Expr (τ :: Γ) τ) (env : VEnv Γ) : (k b : Nat) →
    Value τ → Option (Value τ × {r : Nat // r ≤ b})
  | 0, b, v =>
      (checkMagnitude cap v).map fun w => (w, ⟨b, Nat.le_refl b⟩)
  | _ + 1, 0, _ => none
  | k + 1, n + 1, v =>
      (checkMagnitude cap v).bind fun _ =>
      (evalBounded cap n body (.cons v env)).bind
        fun ⟨v', ⟨b₁, hb₁⟩⟩ =>
      (loopBounded cap body env k b₁ v').map fun ⟨w, ⟨r, hr⟩⟩ =>
        (w, ⟨r, Nat.le_trans hr (Nat.le_trans hb₁ (Nat.le_succ n))⟩)
termination_by _ b _ => b
decreasing_by all_goals omega

end

/-- Bounded execution entry point: the weighted gate fixes
weight, total-step budget and intermediate magnitude cap
together.  Refusal is gate rejection, budget exhaustion, or an
intermediate (or final) base value exceeding `cap`. -/
def runClosedStepsBounded (maxWeight budget cap : Nat) (τ : Ty)
    (r : Raw) : Option (Value τ) :=
  (checkClosedWeighted maxWeight τ r).bind fun e =>
    (evalBounded cap budget e .nil).map Prod.fst

end AxiomLang
