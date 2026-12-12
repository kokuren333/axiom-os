import AxiomVM.StopReason

/-! Lane 5 tests: machine-readable stop reasons (thread 13 item 3). -/

open AxiomLang AxiomVM

def sum5 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)
def sum5Code : List LInstr := (lcompile sum5 (topSlots 0)).getD []

-- the code table is fixed
example : (BTrap.vm .stackOverflow).code = 1 := rfl
example : (BTrap.vm .stackUnderflow).code = 2 := rfl
example : (BTrap.vm .typeMismatch).code = 3 := rfl
example : (BTrap.vm .unboundVar).code = 4 := rfl
example : (BTrap.vm .badFinalStack).code = 5 := rfl
example : BTrap.badJump.code = 6 := rfl
example : BTrap.ofCode 0 = none := rfl
example : BTrap.ofCode 7 = none := rfl
example : BTrap.ofCode 1000000 = none := BTrap.ofCode_eq_none (by omega)

-- JSON of each kind
example : (runSlices 3 [] [10, 10, 13] sum5Code []).toJson =
    "{\"kind\":\"done\",\"fuel\":0,\"stack\":[{\"int\":15}]}" := rfl
example : (runSlices 3 [] [20, 20] sum5Code []).toJson =
    "{\"kind\":\"done\",\"fuel\":7,\"stack\":[{\"int\":15}]}" := rfl
-- a yield shows no machine state
example : (runSlices 3 [] [10, 10, 12] sum5Code []).toJson = "{\"kind\":\"yield\"}" := rfl
example : (runSlices 2 [] [5, 5] sum5Code []).toJson =
    "{\"kind\":\"trap\",\"code\":1,\"reason\":\"stack_overflow\"}" := rfl
example : (runSlices 4 [] [1, 1] [.op (.pushInt 1), .jmp 5] []).toJson =
    "{\"kind\":\"trap\",\"code\":6,\"reason\":\"bad_jump\"}" := rfl
example : (runSlices 4 [] [3] [.op (.pushInt 1), .loop []] []).toJson =
    "{\"kind\":\"trap\",\"code\":3,\"reason\":\"type_mismatch\"}" := rfl
-- several values, negative int and bool
example : (LResult.done [.int (-3), .bool true, .nat 7] 2).toJson =
    "{\"kind\":\"done\",\"fuel\":2,\"stack\":[{\"int\":-3},{\"bool\":true},{\"nat\":7}]}" := rfl
example : (LResult.done [] 0).toJson = "{\"kind\":\"done\",\"fuel\":0,\"stack\":[]}" := rfl

-- the kind does not depend on the slicing
example : (runSlices 3 [] [1, 1, 30] sum5Code []).kind = .yield := rfl
example : (runSlices 3 [] [1, 1, 31] sum5Code []).kind = .done := rfl
