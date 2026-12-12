import AxiomVM.Diagnose

/-! Lane 5 tests: machine-readable rejections for the loop VM (thread 11 seq 47). -/

open AxiomLang AxiomVM

/-- `repeat 5 (fun x => x + 3) 0`: compiles, cost 33. -/
def sum5 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)

def incr : Expr [] (.arrow .int .int) := .lam (.add (.var .zero) (.litInt 1))

-- an application inside the else branch: path [2] (third child of ite)
def appInElse : Expr [] .int := .ite (.litBool true) (.litInt 1) (.app incr (.litInt 2))
-- a closure as a loop step: refused at the step, path [1]
def stepNotLam : Expr [(.arrow .int .int)] .int := .repeat (.litNat 2) (.var .zero) (.litInt 0)
-- an application in the body of a step lam: path [1, 0, 1] (step, body, right operand)
def appInBody : Expr [] .int :=
  .repeat (.litNat 2) (.lam (.add (.var .zero) (.app (.lam (.var .zero)) (.litInt 1)))) (.litInt 0)
-- a function-typed loop: refused at the root
def loopOfFun : Expr [] (.arrow .int .int) := .repeat (.litNat 1) (.lam (.var .zero)) incr
-- the first failing child is reported (left operand before right)
def twoBad : Expr [] .int := .add (.app incr (.litInt 0)) (.app incr (.litInt 1))

example : (lcompileE sum5 (topSlots 0)).toOption = lcompile sum5 (topSlots 0) := rfl
example : (lcompileE sum5 (topSlots 0)).toOption.isSome = true := rfl
example : lcompileE appInElse (topSlots 0) = .error ⟨.appCall, [2]⟩ := rfl
example : lcompileE stepNotLam (topSlots 1) = .error ⟨.loopStepNotLam, [1]⟩ := rfl
example : lcompileE appInBody (topSlots 0) = .error ⟨.appCall, [1, 0, 1]⟩ := rfl
example : lcompileE loopOfFun (topSlots 0) = .error ⟨.higherOrderLoop, []⟩ := rfl
example : lcompileE twoBad (topSlots 0) = .error ⟨.appCall, [0]⟩ := rfl
example : lcompileE (.var .zero : Expr [.int] .int) [] = .error ⟨.unboundVar, []⟩ := rfl
example : lcompileE (incr : Expr [] _) [] = .error ⟨.lamValue, []⟩ := rfl
-- each refusal really is a refusal of lcompile
example : lcompile appInBody (topSlots 0) = none :=
  (lcompileE_error_iff _ _).1 ⟨_, rfl⟩

-- JSON
example : CompileError.toJson ⟨.appCall, [1, 0, 1]⟩ =
    "{\"kind\":\"compile_error\",\"code\":4,\"reason\":\"app_call\",\"path\":[1,0,1]}" := rfl
example : CompileError.toJson ⟨.higherOrderLoop, []⟩ =
    "{\"kind\":\"compile_error\",\"code\":5,\"reason\":\"higher_order_loop\",\"path\":[]}" := rfl

-- fuel: 32 is short by one, 33 is enough
example : fuelReport sum5 .nil 32 = some ⟨32, 33⟩ := rfl
example : fuelReport sum5 .nil 33 = none := rfl
example : fuelReport sum5 .nil 0 = some ⟨0, 33⟩ := rfl
example : FuelReport.toJson ⟨32, 33⟩ = "{\"kind\":\"fuel_short\",\"granted\":32,\"needed\":33}" := rfl

-- the general theorems, instantiated
example (r : FuelReport) (hr : fuelReport sum5 .nil 20 = some r) :
    lrun 3 r.needed [] ((lcompile sum5 (topSlots 0)).getD []) = .cont [.int 15] 0 :=
  (fuelReport_some sum5 .nil rfl rfl rfl 3 20 (by decide) r hr).2.2.1
example : lrun 3 40 [] ((lcompile sum5 (topSlots 0)).getD []) = .cont [.int 15] 7 :=
  fuelReport_none sum5 .nil rfl rfl rfl 3 40 (by decide) rfl

-- reason codes
example : CompileReason.ofCode 0 = none := rfl
example : CompileReason.ofCode 7 = none := rfl

-- where the path points (research (29)): the node at each reported path
example : atPath appInBody [1, 0, 1] = some ⟨.app, true⟩ := rfl
example : atPath appInElse [2] = some ⟨.app, true⟩ := rfl
example : atPath stepNotLam [1] = some ⟨.var, false⟩ := rfl
example : atPath stepNotLam [] = some ⟨.repeat, true⟩ := rfl
example : atPath loopOfFun [] = some ⟨.repeat, false⟩ := rfl
example : atPath loopOfFun [1] = some ⟨.lam, false⟩ := rfl
example : atPath appInBody [3] = none := rfl
example : exprDepth appInBody = 5 := rfl
-- the general theorems, instantiated
example : (⟨.appCall, [1, 0, 1]⟩ : CompileError).ExplainedBy (atPath appInBody) :=
  lcompileE_error_explained appInBody (topSlots 0) rfl
example : [1, 0, 1].length ≤ exprDepth appInBody :=
  lcompileE_error_path_le appInBody (topSlots 0) (err := ⟨.appCall, [1, 0, 1]⟩) rfl
