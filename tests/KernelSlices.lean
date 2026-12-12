import AxiomProofs.KernelSlices

/-! Lane 5 tests: quantum additivity of the kernel's `execPartial`. -/

open AxiomVM AxiomVM.Kernel

/-- (1 + 2) * 3 on the select VM: 5 instructions. -/
def prog : List Instr := [.pushInt 1, .pushInt 2, .add, .pushInt 3, .mul]

example : execPartial 4 [] 5 prog [] = .done [.int 9] 5 := rfl
-- any split into quanta that sums to 5 gives the same result and count
example : execQuanta 4 [] [2, 2, 1] prog [] = .done [.int 9] 5 := rfl
example : execQuanta 4 [] [1, 1, 1, 1, 1] prog [] = .done [.int 9] 5 := rfl
example : execQuanta 4 [] [0, 3, 0, 2] prog [] = .done [.int 9] 5 := rfl
-- more fuel than needed: the count stays 5
example : execQuanta 4 [] [4, 4] prog [] = .done [.int 9] 5 := rfl
-- a split that sums to 3 suspends at the same place as one quantum of 3
example : execQuanta 4 [] [1, 2] prog [] = .suspended [.pushInt 3, .mul] [.int 3] 3 := rfl
example : execPartial 4 [] 3 prog [] = .suspended [.pushInt 3, .mul] [.int 3] 3 := rfl
-- a trap keeps its reason and the count of executed instructions
example : execQuanta 1 [] [1, 1, 5] prog [] = .trapped .stackOverflow 2 := rfl
example : execPartial 1 [] 7 prog [] = .trapped .stackOverflow 2 := rfl
example : execQuanta 4 [] [1, 1] [.pushInt 1, .add] [] = .trapped .stackUnderflow 2 := rfl
