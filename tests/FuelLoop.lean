import AxiomVM.FuelLoop

/-! Lane 5 tests: loop location of a fuel stop, and one code space
for host stops (thread 11 seq 63 item 5, seq 93 item 3). -/

open AxiomLang AxiomVM AxiomVM.Kernel

/-- `repeat 5 (fun x => x + 3) 0`: one loop, cost 33. -/
def sum5 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)
def sum5c : List LInstr := (lcompile sum5 (topSlots 0)).getD []

/-- Two nested loops, cost 39. -/
def nest : Expr [] .int :=
  .repeat (.litNat 2)
    (.lam (.repeat (.litNat 2) (.lam (.add (.var .zero) (.litInt 1))) (.var .zero)))
    (.litInt 0)
def nestc : List LInstr := (lcompile nest (topSlots 0)).getD []

def stopJson (code : List LInstr) (fuel : Nat) : Option String :=
  (runStop code (lresumeM 8 [] fuel code [] none)).map HostStop.toJson

-- the program's loops
example : (lloops sum5c).length = 1 := rfl
example : (lloops nestc).length = 2 := rfl

-- fuel short before the loop starts: class 300, no loop named
example : stopJson sum5c 2 = some "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":null}" := rfl
-- fuel short in the third iteration: loop 0, two iterations left after it
example : stopJson sum5c 20 =
    some "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":{\"index\":0,\"left\":2}}" := rfl
-- one unit short (the boundary of `fuelReport`, granted 32, needed 33)
example : stopJson sum5c 32 =
    some "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":{\"index\":0,\"left\":0}}" := rfl
example : stopJson sum5c 33 = none := rfl
example : fuelReport sum5 .nil 32 = some ⟨32, 33⟩ := rfl

-- nested: the outer loop is index 0, the inner loop index 1
example : stopJson nestc 4 =
    some "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":{\"index\":0,\"left\":1}}" := rfl
example : stopJson nestc 7 =
    some "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":{\"index\":1,\"left\":1}}" := rfl
example : stopJson nestc 38 =
    some "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":{\"index\":1,\"left\":0}}" := rfl
example : stopJson nestc 39 = none := rfl
-- honest limit: at fuel 18 the inner loop has finished and only the
-- outer loop's own three instructions remain, but the mark is still the
-- most recent iteration started, the inner one
example : stopJson nestc 18 =
    some "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":{\"index\":1,\"left\":0}}" := rfl
def yieldLen : LResult → Nat
  | .yield c _ => c.length
  | _ => 0
example : yieldLen (lresumeM 8 [] 18 nestc [] none).1 = 3 := rfl

-- the mark changes nothing
example : (lresumeM 8 [] 20 sum5c [] none).1 = lresume 8 [] 20 sum5c [] :=
  lresumeM_fst 8 [] 20 sum5c [] none

-- input out of range: class 401, from the value alone
example : (inputStop (.nat (2 ^ 64))).map HostStop.toJson =
    some "{\"kind\":\"input_rejected\",\"code\":401,\"reason\":\"out_of_range\"}" := rfl
example : (inputStop (.nat 5)).map HostStop.toJson = none := rfl
example : (inputStop (.int (-(2 ^ 63) - 1))).isSome = true := rfl
example (st : KernelState) : sendWire st 1 0 (.nat (2 ^ 64)) = none :=
  inputStop_sendWire (hs := ⟨.input .outOfRange, none⟩) rfl st 1 0

-- the requested pair, and the other classes
example : StopClass.fuel.code = 300 := rfl
example : (StopClass.input .outOfRange).code = 401 := rfl
example : StopClass.fuel.code ≠ (StopClass.input .outOfRange).code := by decide
example : (StopClass.compile .appCall).code = 104 := rfl
example : (StopClass.trap (.vm .stackUnderflow)).code = 202 := rfl
-- compile code 2 and trap code 2 are different numbers here
example : (StopClass.compile .unboundVar).code ≠ (StopClass.trap (.vm .stackUnderflow)).code := by
  decide
example : StopClass.ofCode 300 = some .fuel := rfl
example : StopClass.ofCode 401 = some (.input .outOfRange) := rfl
example : StopClass.ofCode 207 = none := rfl
example : StopClass.ofCode 0 = none := rfl
