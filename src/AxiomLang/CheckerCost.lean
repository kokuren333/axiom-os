import AxiomLang.Entry

/-!
# Checker complexity budget (first slice)

Owner-approved complexity-budget requirement (2026-12-12): major
operations carry a stated asymptotic bound backed by proof or by
conditioned measurement.  This module covers one operation: type
checking (`infer`, the Proof Gate front-end).

`inferCounted` is `infer` with an explicit step counter threaded
through the same traversal: one unit per `Raw` node visited, one unit
per context cell traversed by variable lookup, and `τ.size + σ.size`
units for an `expect` type-equality check between expected `τ` and
inferred `σ` (an upper charge for structural equality on `Ty`).
Proofs in `proofs/AxiomProofs/CheckerCost.lean` show the counted
checker returns exactly what `infer` returns, and that its cost is at
most `20 * r.size * checkerCostFactor Γ r`, where the factor is
`Γ.length + ctxWeight Γ + r.weight + r.size + 2`.
For a closed submission (`Γ = []`) that is `O(size * weight)`, and
since `size ≤ weight`, `O(weight^2)` in the literal-aware submission
weight the weight-bounded gate already fixes before checking.

Honest scope: this is a step-count model of the checker's own
traversal, not a wall-clock, heap, or Lean-runtime bound, and it is
not a lower bound, so no optimality claim is made.  The quadratic
factor comes from variable lookup scanning the context and from
type-equality checks whose types can be as large as the submission
weight; tightening either is future work, recorded as unproved in
`spec/STATUS.json`.
-/

namespace AxiomLang

/-- Total size of the types in a context. -/
def ctxWeight : List Ty → Nat
  | [] => 0
  | τ :: Γ => τ.size + ctxWeight Γ

/-- Per-node cost factor: context scan length, context type sizes,
submission weight and node count. -/
def checkerCostFactor (Γ : List Ty) (r : Raw) : Nat :=
  Γ.length + ctxWeight Γ + r.weight + r.size + 2

/-- `lookupVar` with a step counter: one unit per context cell
traversed. -/
def lookupCounted : (Γ : List Ty) → Nat →
    Option (Σ τ, Var Γ τ) × Nat
  | [], _ => (none, 1)
  | τ :: _, 0 => (some ⟨τ, .zero⟩, 1)
  | _ :: Γ, n + 1 =>
      let (o, c) := lookupCounted Γ n
      (o.map fun ⟨τ, v⟩ => ⟨τ, .succ v⟩, c + 1)

/-- `expect` with a step counter: the type-equality check is charged
the sizes of both types compared. -/
def expectCounted {Γ : List Ty} (τ : Ty) :
    Option (Σ σ, Expr Γ σ) → Option (Expr Γ τ) × Nat
  | none => (none, τ.size)
  | some ⟨σ, e⟩ =>
      (if h : σ = τ then some (castExpr h e) else none, τ.size + σ.size)

/-- `infer` with a step counter threaded through the identical
traversal.  Every node charges one unit plus the charges of the
sub-checks and `expect` calls `infer` actually performs. -/
def inferCounted (Γ : List Ty) : Raw →
    Option (Σ τ, Expr Γ τ) × Nat
  | .litNat n => (some ⟨.nat, .litNat n⟩, 1)
  | .litInt n => (some ⟨.int, .litInt n⟩, 1)
  | .litBool b => (some ⟨.bool, .litBool b⟩, 1)
  | .var i =>
      let (o, c) := lookupCounted Γ i
      (o.map fun ⟨τ, v⟩ => ⟨τ, .var v⟩, c + 1)
  | .lam dom body =>
      let (o, c) := inferCounted (dom :: Γ) body
      (o.map fun ⟨τ, e⟩ => ⟨.arrow dom τ, .lam e⟩, c + 1)
  | .app f a =>
      let (of, cf) := inferCounted Γ f
      match of with
      | some ⟨.arrow σ τ, f'⟩ =>
          let (oa, ca) := inferCounted Γ a
          let (oe, ce) := expectCounted σ oa
          (oe.map fun a' => ⟨τ, .app f' a'⟩, cf + ca + ce + 1)
      | _ => (none, cf + 1)
  | .ite c t e =>
      let (oc, cc) := inferCounted Γ c
      let (oc', ce1) := expectCounted .bool oc
      match oc' with
      | none => (none, cc + ce1 + 1)
      | some c' =>
          let (ot, ct) := inferCounted Γ t
          match ot with
          | none => (none, cc + ce1 + ct + 1)
          | some ⟨τ, t'⟩ =>
              let (oe, ce) := inferCounted Γ e
              let (oe', ce2) := expectCounted τ oe
              (oe'.map fun e' => ⟨τ, .ite c' t' e'⟩,
                cc + ce1 + ct + ce + ce2 + 1)
  | .add a b =>
      let (oa, ca) := inferCounted Γ a
      let (oa', ce1) := expectCounted .int oa
      match oa' with
      | none => (none, ca + ce1 + 1)
      | some a' =>
          let (ob, cb) := inferCounted Γ b
          let (ob', ce2) := expectCounted .int ob
          (ob'.map fun b' => ⟨.int, .add a' b'⟩, ca + ce1 + cb + ce2 + 1)
  | .sub a b =>
      let (oa, ca) := inferCounted Γ a
      let (oa', ce1) := expectCounted .int oa
      match oa' with
      | none => (none, ca + ce1 + 1)
      | some a' =>
          let (ob, cb) := inferCounted Γ b
          let (ob', ce2) := expectCounted .int ob
          (ob'.map fun b' => ⟨.int, .sub a' b'⟩, ca + ce1 + cb + ce2 + 1)
  | .mul a b =>
      let (oa, ca) := inferCounted Γ a
      let (oa', ce1) := expectCounted .int oa
      match oa' with
      | none => (none, ca + ce1 + 1)
      | some a' =>
          let (ob, cb) := inferCounted Γ b
          let (ob', ce2) := expectCounted .int ob
          (ob'.map fun b' => ⟨.int, .mul a' b'⟩, ca + ce1 + cb + ce2 + 1)
  | .lt a b =>
      let (oa, ca) := inferCounted Γ a
      let (oa', ce1) := expectCounted .int oa
      match oa' with
      | none => (none, ca + ce1 + 1)
      | some a' =>
          let (ob, cb) := inferCounted Γ b
          let (ob', ce2) := expectCounted .int ob
          (ob'.map fun b' => ⟨.bool, .lt a' b'⟩, ca + ce1 + cb + ce2 + 1)
  | .eqNat a b =>
      let (oa, ca) := inferCounted Γ a
      let (oa', ce1) := expectCounted .nat oa
      match oa' with
      | none => (none, ca + ce1 + 1)
      | some a' =>
          let (ob, cb) := inferCounted Γ b
          let (ob', ce2) := expectCounted .nat ob
          (ob'.map fun b' => ⟨.bool, .eqNat a' b'⟩, ca + ce1 + cb + ce2 + 1)
  | .repeat count step init =>
      let (oc, cc) := inferCounted Γ count
      let (oc', ce1) := expectCounted .nat oc
      match oc' with
      | none => (none, cc + ce1 + 1)
      | some count' =>
          let (oi, ci) := inferCounted Γ init
          match oi with
          | none => (none, cc + ce1 + ci + 1)
          | some ⟨τ, init'⟩ =>
              let (os, cs) := inferCounted Γ step
              let (os', ce2) := expectCounted (.arrow τ τ) os
              (os'.map fun step' => ⟨τ, .repeat count' step' init'⟩,
                cc + ce1 + ci + cs + ce2 + 1)

end AxiomLang
