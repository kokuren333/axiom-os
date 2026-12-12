import AxiomProofs.SelectSteps
import AxiomProofs.Steps

/-! # Select-VM fuel connection (lane 1, R18-1 / R18-2)

The `evalSteps` total-step budget does not bind select-VM fuel;
the weighted gate does (`AxiomVM.weighted_gate_to_select_vm`).
Both round-18 examples are pinned here by number. -/

open AxiomLang AxiomVM

/-- R18-1: `ite true 0 (1 + (2 + 3))`.  Source total steps: 3
(budget 3 accepted).  Select VM: 8 instructions, so fuel 3 runs
out of fuel while fuel 8 completes with `.int 0`.  Weight 14
bounds the 8-instruction fuel, as `weighted_gate_to_select_vm`
proves in general. -/
def exR181 : Expr [] .int :=
  .ite (.litBool true) (.litInt 0)
    (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))

private def asInt : Option (AxiomLang.Value .int) → Option Int
  | some (.int n) => some n
  | none => none

example : exR181.erase.weight = 14 := rfl
example : (compile exR181).map List.length = some 8 := rfl
example : budget exR181 = some (8, 5) := rfl
example : asInt ((evalSteps 3 exR181 .nil).map Prod.fst) = some 0 := by
  simp [exR181, asInt, evalSteps]
example : (compile exR181).map (run 8 3 []) = some (.inr ()) := rfl
example : (compile exR181).map (run 8 8 []) =
    some (.inl (.ok (.int 0))) := rfl

/-- R18-2: `ite true 0 1`.  Budget pair is `(4, 3)`: 4 instructions,
stack depth 3.  `maxStack` 2 traps `stackOverflow` (condition,
then-value and else-value are all pushed); `maxStack` 3 completes.
The full budget pair must be used, not fuel alone. -/
def exR182 : Expr [] .int :=
  .ite (.litBool true) (.litInt 0) (.litInt 1)

example : budget exR182 = some (4, 3) := rfl
example : (compile exR182).map (run 2 4 []) =
    some (.inl (.error .stackOverflow)) := rfl
example : (compile exR182).map (run 3 4 []) =
    some (.inl (.ok (.int 0))) := rfl
