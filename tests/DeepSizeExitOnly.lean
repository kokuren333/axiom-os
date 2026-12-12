import AxiomLang

open AxiomLang

/-!
# Deep size is an exit-only gate (R17-1, >>85)

`runClosedStepsBoundedSized` applies `checkDeepSize` to the returned
value only.  An intermediate closure may exceed `sizeCap` mid-run and
still be accepted, as long as the final value is within the cap.
That is intended scope, not a refutation of any theorem: the size
gate bounds the returned value, and the growth invariant bounds a
produced value by `3 ^ budget`; neither bounds peak or intermediate
materialisation.  A per-step size gate does not exist (see
`spec/status/unverified.json`).

The concrete example below is >>85's R17-1 example with one
correction: as posted, the outer lambda's domain is `.int` while its
argument is the inner closure of type `.arrow .int .int`, so the
program is ill-typed and the gate rejects it (the checker, not the
size gate, refuses).  With the domain corrected to
`.arrow .int .int` the program is well-typed, `Raw.weight` is 13
(not 11), and it is accepted at `sizeCap 1` and refused at
`sizeCap 0`, while the intermediate closure has deep size 2.
-/

/-- R17-1 example, corrected domain: outer lambda takes the inner
closure and discards it, returning `0`. -/
def r17ExitOnly : Raw :=
  .app (.lam (.arrow .int .int) (.litInt 0))
    (.app (.lam .int (.lam .int (.litInt 0))) (.litInt 0))

/-- The inner application on its own: produces the closure over
environment `[0]`. -/
def r17Inner : Raw :=
  .app (.lam .int (.lam .int (.litInt 0))) (.litInt 0)

-- Corrected weight: 13 (the posted 11 assumed the ill-typed `.int` domain).
example : r17ExitOnly.weight = 13 := rfl

-- Accepted with cap 0, sizeCap 1: final value `.int 0` has deep size 1.
example : (runClosedStepsBoundedSized 20 8 0 1 .int r17ExitOnly).isSome = true := by
  simp [r17ExitOnly, runClosedStepsBoundedSized, runClosedStepsBoundedDeep,
    runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, Ty.size, castExpr,
    evalBounded, checkMagnitude, Value.magnitude, checkDeepMagnitude, checkDeepSize,
    Value.deepMagnitude, Value.deepSize]

-- Same run refused when sizeCap is 0 (returned value deep size 1 > 0).
example : (runClosedStepsBoundedSized 20 8 0 0 .int r17ExitOnly).isNone = true := by
  simp [r17ExitOnly, runClosedStepsBoundedSized, runClosedStepsBoundedDeep,
    runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, Ty.size, castExpr,
    evalBounded, checkMagnitude, Value.magnitude, checkDeepMagnitude, checkDeepSize,
    Value.deepMagnitude, Value.deepSize]

-- The intermediate closure carries environment `[0]`: deep size 2,
-- which exceeds sizeCap 1 yet escapes the exit-only gate.
example :
    ((runClosedStepsBounded 20 8 0 (.arrow .int .int) r17Inner).map
      Value.deepSize) = some 2 := by
  simp [r17Inner, runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, Ty.size, castExpr,
    evalBounded, checkMagnitude, Value.magnitude, Value.deepSize, VEnv.deepSize]
