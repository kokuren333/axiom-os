import AxiomLang.Bounded
import AxiomVM.Encoding

/-!
Exercise the bounded source decision before handoff to the encoded VM
in this test harness. This is not a new VM entry point or a claim about
the actual Proof Gate, machine memory, or arithmetic execution time.
-/
namespace Lane6.BoundedSourceAdmission

open AxiomLang

-- Both literals and the final result fit magnitude 5, but the first
-- product has magnitude 6 before the subtraction.
private def submission : Raw :=
  .sub (.mul (.litInt 2) (.litInt 3))
    (.add (.litInt 1) (.litInt 4))

private def bytecodeAfterBoundedSource (cap : Nat) : Option (List Bool) := do
  let _ ← runClosedStepsBounded 100 7 cap .int submission
  let e ← checkClosedWeighted 100 .int submission
  let code ← AxiomVM.compile e
  pure (AxiomVM.encodeCode code)

example : runClosedStepsCapped 100 7 5 .int submission = some (.int 1) := by
  simp [runClosedStepsCapped, runClosedSteps, submission, checkClosedWeighted,
    Raw.weight, checkClosed, infer, expect, castExpr, evalSteps, Value.magnitude]

private theorem rejectsIntermediate :
    runClosedStepsBounded 100 7 5 .int submission = none := by
  simp [runClosedStepsBounded, submission, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, castExpr, evalBounded, checkMagnitude, checkedMul, checkedAdd, checkedSub, Value.magnitude]

private theorem admitsAtBoundary :
    runClosedStepsBounded 100 7 6 .int submission = some (.int 1) := by
  simp [runClosedStepsBounded, submission, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, castExpr, evalBounded, checkMagnitude, checkedMul, checkedAdd, checkedSub, Value.magnitude]

example : bytecodeAfterBoundedSource 5 = none := by
  simp [bytecodeAfterBoundedSource, rejectsIntermediate]

example : (bytecodeAfterBoundedSource 6).bind (AxiomVM.runEncoded 3 7 []) =
    some (.inl (.ok (.int 1))) := by
  unfold bytecodeAfterBoundedSource
  rw [admitsAtBoundary]
  rfl

end Lane6.BoundedSourceAdmission
