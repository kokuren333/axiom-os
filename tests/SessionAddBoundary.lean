import AxiomVM.SessionEntry

namespace SessionAddBoundary
open AxiomLang AxiomVM AxiomVM.Kernel

private def sumWithEight (n : Int) : Raw := .add (.litInt 8) (.litInt n)

/-- Change only the second operand. Raising the receiver cap by one
    admits the very expression refused by the fixed receiver. -/
theorem adjacentWeights :
    sessionCap = 20 ∧
    (sumWithEight 9).weight = 20 ∧
    (sumWithEight 10).weight = 21 ∧
    (sessionBootRawAt 21 (sumWithEight 10)).isSome = true ∧
    sessionBootRaw (sumWithEight 10) = none ∧
    sessionRunRaw 1 3 3 (sumWithEight 10) = none ∧
    (sessionRunRaw 1 3 3 (sumWithEight 9)).map
      (fun (s, used) => (s.finished, s.trapped, used)) =
        some ([(1, [.int 17])], [], 3) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms adjacentWeights
end SessionAddBoundary
