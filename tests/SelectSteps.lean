import AxiomProofs.SelectSteps
import AxiomProofs.Steps
import AxiomVM.Kernel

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

example : exR182.erase.weight = 5 := rfl
example : budget exR182 = some (4, 3) := rfl
example : (compile exR182).map (run 2 4 []) =
    some (.inl (.error .stackOverflow)) := rfl
example : (compile exR182).map (run 3 4 []) =
    some (.inl (.ok (.int 0))) := rfl

/-- kokuren-dot's contrast pair (thread 11 seq 102), pinned:
same source budget (3) and same result (7), but the untaken
branch changes the weight and the VM budget.  Weight is an
input-side bound over the whole term (including the branch never
taken); the VM budget is the (fuel, stack) pair of the whole
compiled program; the source step budget counts only the taken
path (`AxiomLang.evalSteps_ite_fst`).  The three must not be
collapsed into one "remaining fuel" by a host or a diagnostic. -/
def exDot1 : Expr [] .int :=
  .ite (.litBool false) (.litInt 1) (.litInt 7)

def exDot2 : Expr [] .int :=
  .ite (.litBool false) (.add (.litInt 2) (.litInt 3)) (.litInt 7)

example : exDot1.erase.weight = 12 := rfl
example : exDot2.erase.weight = 18 := rfl
example : budget exDot1 = some (4, 3) := rfl
example : budget exDot2 = some (6, 3) := rfl
example : asInt ((evalSteps 3 exDot1 .nil).map Prod.fst) = some 7 := by
  simp [exDot1, asInt, evalSteps]
example : asInt ((evalSteps 3 exDot2 .nil).map Prod.fst) = some 7 := by
  simp [exDot2, asInt, evalSteps]
example : (compile exDot1).map (run 3 4 []) =
    some (.inl (.ok (.int 7))) := rfl
example : (compile exDot2).map (run 3 6 []) =
    some (.inl (.ok (.int 7))) := rfl
-- The weight gate at 12 accepts the first and rejects the second.
example : exDot1.erase.weight ≤ 12 := by decide
example : ¬ exDot2.erase.weight ≤ 12 := by decide

/-- astra seq 103 item 3 / kokuren-dot seq 105: same weight, same
VM budget pair, same final result — but a different intermediate
value at a pause.  Both branches are compiled and the untaken
branch is evaluated before `select`, so after 5 of 6 instructions
the stack head is the untaken branch's value (0 for `3 - 3`,
9 for `3 * 3`); the 6th instruction (`select`) discards it and
both finish with 0.  Acceptance must therefore check the final
result and any bound on a saved intermediate state as separate
items: agreement of the final result does not certify the
intermediate state, and the appearance of 9 in the VM is not a
counterexample to the source cap or to the weight→fuel theorem
(`weighted_gate_to_select_vm`), which bound fuel, not
intermediate values. -/
def exA3a : Expr [] .int :=
  .ite (.litBool true) (.litInt 0) (.sub (.litInt 3) (.litInt 3))
def exA3b : Expr [] .int :=
  .ite (.litBool true) (.litInt 0) (.mul (.litInt 3) (.litInt 3))

example : exA3a.erase.weight = 12 := rfl
example : exA3b.erase.weight = 12 := rfl
example : budget exA3a = some (6, 4) := rfl
example : budget exA3b = some (6, 4) := rfl
example : asInt ((evalSteps 3 exA3a .nil).map Prod.fst) = some 0 := by
  simp [exA3a, asInt, evalSteps]
example : asInt ((evalSteps 3 exA3b .nil).map Prod.fst) = some 0 := by
  simp [exA3b, asInt, evalSteps]
-- After 5 instructions the run is suspended on `select` with the
-- untaken branch's value on top of the stack: 0 vs 9.
example : (compile exA3a).map (fun code =>
    AxiomVM.Kernel.execPartial 4 [] 5 code []) =
    some (AxiomVM.Kernel.Partial.suspended [.select]
      [.int 0, .int 0, .bool true] 5) := rfl
example : (compile exA3b).map (fun code =>
    AxiomVM.Kernel.execPartial 4 [] 5 code []) =
    some (AxiomVM.Kernel.Partial.suspended [.select]
      [.int 9, .int 0, .bool true] 5) := rfl
-- The 6th instruction selects the taken branch; both finish with 0.
example : (compile exA3a).map (fun code =>
    AxiomVM.Kernel.execPartial 4 [] 6 code []) =
    some (AxiomVM.Kernel.Partial.done [.int 0] 6) := rfl
example : (compile exA3b).map (fun code =>
    AxiomVM.Kernel.execPartial 4 [] 6 code []) =
    some (AxiomVM.Kernel.Partial.done [.int 0] 6) := rfl
