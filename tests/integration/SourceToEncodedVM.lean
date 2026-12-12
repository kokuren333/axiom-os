import AxiomLang.Steps
import AxiomVM.Encoding

/-!
A cross-layer regression for the current first-order, eager-select VM.
A closed Raw program passes the source gate, is compiled and encoded,
and is decoded and run. The three assertions at VM intake distinguish
a successful value, insufficient execution budget, and malformed input.
The constants are model-level limits, not wall-clock or heap bounds.
-/
namespace Lane6.SourceToEncodedVM

open AxiomLang

private def submitted : AxiomLang.Raw :=
  .ite (.lt (.litInt 1) (.litInt 2))
    (.add (.litInt 9) (.litInt 3)) (.litInt 0)

private def admittedEncoding : Option (List Bool) :=
  ((AxiomLang.checkClosedWeighted 100 .int submitted).bind
    AxiomVM.compile).map AxiomVM.encodeCode

private def vmOutcome (stackSlots instructionFuel : Nat) :
    Option (Except AxiomVM.Trap AxiomVM.Value ⊕ Unit) :=
  admittedEncoding.bind (AxiomVM.runEncoded stackSlots instructionFuel [])

-- Source work counts the conditional, the guard and the selected branch.
example : AxiomLang.runClosedSteps 100 6 .int submitted = none := by
  simp [runClosedSteps, submitted, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, castExpr, evalSteps]

example :
    AxiomLang.runClosedSteps 100 7 .int submitted = some (.int 12) := by
  simp [runClosedSteps, submitted, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, castExpr, evalSteps]

-- The current VM compiles three guard instructions, three then
-- instructions, one else instruction, and select.
example : vmOutcome 3 7 = some (.inr ()) := by
  rfl

example : vmOutcome 3 8 = some (.inl (.ok (.int 12))) := by
  rfl

example : vmOutcome 2 8 = some (.inl (.error .stackOverflow)) := by
  rfl

-- One bit cannot be a whole instruction tag; decoding fails before execution.
example : AxiomVM.runEncoded 3 8 [] [true] = none := by
  rfl

end Lane6.SourceToEncodedVM
