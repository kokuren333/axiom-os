import AxiomLang.DeepMagnitude

/-!
# Deep size: how much environment a value carries

`Value.deepMagnitude` bounds the largest base value a closure
captures, but not how much it captures: a closure over an
environment of a million small values measures small.  This
module defines the complementary measure.  `Value.deepSize`
counts value nodes: a base value is `1`, a closure is `1` plus
the deep size of its captured environment, and an environment's
deep size is the sum over its entries.  Environment length is
therefore at most deep size, and every value reachable by lookup
has deep size at most its environment's.

`checkDeepSize` refuses a value whose deep size exceeds a
gate-fixed `sizeCap`, closures included through what they
capture.  `runClosedStepsBoundedSized` is
`runClosedStepsBoundedDeep` (magnitude cap, deep check on the
returned value) plus this size check on the returned value, so
a returned closure is refused when the environment it carries
is too large, however small its entries are.

The invariant proved in `proofs/AxiomProofs/DeepSize.lean`:
bounded evaluation can grow deep size at most exponentially in
the steps it actually consumes — a produced value's deep size
is at most `3 ^ (budget - remaining) * (env.deepSize + 1)`, so
a closed run's returned value has deep size at most
`3 ^ budget`.  The factor is not tight; it is the closed form
the induction closes under, because one application can combine
two values each already grown from the same environment.

Honest limits: deep size counts value nodes, not bytes.  A
single nat/int node can still hold a magnitude up to `cap`
(that is what the magnitude cap bounds), a closure body is code
bounded by the gate's weight check and contributes nothing
here, and sharing is counted per reference path, not per heap
cell — this is a source-level size measure, not a VM heap or
wall-clock bound, and it is not yet connected to the VM lane's
instruction fuel.  The size gate is exit-only: `checkDeepSize`
is applied to the returned value, so an intermediate closure
may exceed `sizeCap` mid-run and still be accepted (pinned by
`tests/DeepSizeExitOnly.lean`, R17-1); peak materialisation is
bounded only by the `3 ^ budget` growth invariant, not by
`sizeCap`, and no per-step size gate exists.
-/

namespace AxiomLang

mutual

/-- Deep size of a value, in value nodes: base values are `1`;
a closure is `1` plus the deep size of its captured
environment.  The body contributes nothing (it is code, bounded
by the gate's weight check, not a produced value). -/
def Value.deepSize : Value τ → Nat
  | .nat _ => 1
  | .int _ => 1
  | .bool _ => 1
  | .closure env _ => 1 + env.deepSize

/-- Deep size of an environment: the sum of the deep sizes of
its values, `0` for the empty environment. -/
def VEnv.deepSize : VEnv Γ → Nat
  | .nil => 0
  | .cons v env => v.deepSize + env.deepSize

end

/-- Number of entries in an environment. -/
def VEnv.length : VEnv Γ → Nat
  | .nil => 0
  | .cons _ env => 1 + env.length

/-- Refuse a value whose deep size exceeds `sizeCap`.  Unlike
the magnitude checks, this sees how much environment a closure
carries, however small the captured values are. -/
def checkDeepSize (sizeCap : Nat) (v : Value τ) : Option (Value τ) :=
  if v.deepSize ≤ sizeCap then some v else none

/-- Bounded execution entry point with deep magnitude and deep
size output checks: `runClosedStepsBoundedDeep`, plus refusal
when the returned value's deep size (captured environment
included, for closures) exceeds `sizeCap`. -/
def runClosedStepsBoundedSized (maxWeight budget cap sizeCap : Nat)
    (τ : Ty) (r : Raw) : Option (Value τ) :=
  (runClosedStepsBoundedDeep maxWeight budget cap τ r).bind
    (checkDeepSize sizeCap)

end AxiomLang
