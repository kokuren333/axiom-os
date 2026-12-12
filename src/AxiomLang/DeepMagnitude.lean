import AxiomLang.Bounded

/-!
# Deep magnitude: closures carry the magnitude of what they capture

`Value.magnitude` returns `none` for closures, so
`checkMagnitude` (and therefore `evalBounded` at a `lam` node, and
the output caps) lets a closure pass however large the base values
in its captured environment are.  Inside a bounded run those values
were checked when produced, but a closure value crossing a boundary
— returned to a caller, stored, or supplied from outside the run —
carries its captured environment with it unchecked.

This module defines the missing measure: `Value.deepMagnitude`
recurses into a closure's captured environment and takes the
maximum base magnitude found there (bool `0`, empty environment
`0`).  `checkDeepMagnitude` refuses a value whose deep magnitude
exceeds the gate-fixed `cap`, closures included.

`runClosedStepsBoundedDeep` is `runClosedStepsBounded` plus this
deep check on the returned value, so a returned closure is refused
when anything it captured exceeds `cap`.

Honest limits, unchanged: this is a maximum-base-magnitude measure,
not a heap-size, environment-length, or body-size bound (a closure
capturing many small values, or a huge body, still measures small).
Wiring the deep check into `evalBounded`'s `lam` case is not done
here; the existing bounded-run theorems are untouched, and the
captured values of closures created inside a bounded run remain
checked at production/lookup time as before.  Proved properties
are in `proofs/AxiomProofs/DeepMagnitude.lean`, including a
counterexample showing the shallow check passes a closure that
the deep check refuses.
-/

namespace AxiomLang

mutual

/-- Deep magnitude of a value: base magnitude for base values;
for a closure, the deep magnitude of its captured environment.
The body contributes nothing (it is code, bounded by the gate's
weight check, not a produced value). -/
def Value.deepMagnitude : Value τ → Nat
  | .nat n => n
  | .int n => n.natAbs
  | .bool _ => 0
  | .closure env _ => env.deepMagnitude

/-- Deep magnitude of an environment: the maximum deep magnitude
of its values, `0` for the empty environment. -/
def VEnv.deepMagnitude : VEnv Γ → Nat
  | .nil => 0
  | .cons v env => max v.deepMagnitude env.deepMagnitude

end

/-- Refuse a value whose deep magnitude exceeds `cap`.  Unlike
`checkMagnitude`, closures are checked through what they capture. -/
def checkDeepMagnitude (cap : Nat) (v : Value τ) : Option (Value τ) :=
  if v.deepMagnitude ≤ cap then some v else none

/-- Bounded execution entry point with a deep output check:
`runClosedStepsBounded`, plus refusal when the returned value's
deep magnitude (captured environment included, for closures)
exceeds `cap`. -/
def runClosedStepsBoundedDeep (maxWeight budget cap : Nat) (τ : Ty)
    (r : Raw) : Option (Value τ) :=
  (runClosedStepsBounded maxWeight budget cap τ r).bind
    (checkDeepMagnitude cap)

end AxiomLang
