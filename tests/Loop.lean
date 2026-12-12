import AxiomVM.Loop
import AxiomLang.Steps

/-!
Lane 5 tests: bounded loops (`repeat`) on the jump VM.

`AxiomVM.compile` (select VM) and `AxiomVM.bcompile` (jump VM without
loops) both refuse `repeat`; `lcompile` accepts it when the step is a
literal `lam` with a first-order accumulator.
-/

open AxiomLang AxiomVM

/-- `repeat 5 (fun x => x + 3) 0` -/
def sum5 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)

example : sum5.eval .nil = 15 := rfl
example : compile sum5 = none := rfl
example : bcompile sum5 = none := rfl
example : (lcompile sum5 (topSlots 0)).isSome = true := rfl

-- exact path fuel: 1 + 1 + 5 * (3 + 3) + 1 = 33
example : lcost sum5 .nil = 33 := rfl
example : ldepth sum5 = 3 := rfl
example : lrun 3 33 [] ((lcompile sum5 (topSlots 0)).getD []) = .cont [.int 15] 0 := rfl
example : lrun 3 32 [] ((lcompile sum5 (topSlots 0)).getD []) = .outOfFuel := rfl
-- one stack slot too few: the body's literal push overflows
example : lrun 2 33 [] ((lcompile sum5 (topSlots 0)).getD []) =
    .trap (.vm .stackOverflow) := rfl

/-- Static code length is constant while the fuel grows with the
count (lane 4 research (18) section 3: no code-length budget). -/
def sumN (n : Nat) : Expr [] .int :=
  .repeat (.litNat n) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)

example : ((lcompile (sumN 5) (topSlots 0)).getD []).length =
    ((lcompile (sumN 500) (topSlots 0)).getD []).length := rfl
example : lcost (sumN 50) .nil = 303 := rfl
-- a huge count with small fuel runs out of fuel instead of running on
example : lrun 3 50 [] ((lcompile (sumN 1000000000) (topSlots 0)).getD []) =
    .outOfFuel := rfl

/-- Zero iterations: the body never runs. -/
def zeroIter : Expr [] .int :=
  .repeat (.litNat 0) (.lam (.mul (.var .zero) (.litInt 100))) (.litInt 9)

example : lrun 3 (lcost zeroIter .nil) [] ((lcompile zeroIter (topSlots 0)).getD []) =
    .cont [.int 9] 0 := rfl
example : lcost zeroIter .nil = 3 := rfl

/-- Nested loops: the inner body reads the outer accumulator with
`pick`.  `repeat 3 (fun a => repeat 2 (fun b => b + a) a) 1 = 27`. -/
def nested : Expr [] .int :=
  .repeat (.litNat 3)
    (.lam (.repeat (.litNat 2) (.lam (.add (.var .zero) (.var (.succ .zero)))) (.var .zero)))
    (.litInt 1)

example : nested.eval .nil = 27 := rfl
example : lrun (ldepth nested) (lcost nested .nil) []
    ((lcompile nested (topSlots 0)).getD []) = .cont [.int 27] 0 := rfl
example : lrun (ldepth nested) (lcost nested .nil - 1) []
    ((lcompile nested (topSlots 0)).getD []) = .outOfFuel := rfl

/-- A conditional inside the loop body: only the taken branch is
charged at each iteration.  `0 -> 2 -> 4 -> 6 -> 6`. -/
def capped : Expr [] .int :=
  .repeat (.litNat 4)
    (.lam (.ite (.lt (.var .zero) (.litInt 5)) (.add (.var .zero) (.litInt 2)) (.var .zero)))
    (.litInt 0)

example : capped.eval .nil = 6 := rfl
example : lrun (ldepth capped) (lcost capped .nil) []
    ((lcompile capped (topSlots 0)).getD []) = .cont [.int 6] 0 := rfl

/-- Outer environment variables are read with `load`, loop variables
with `pick`: `fun y => repeat 2 (fun x => x * y) 1` at `y = 5` is 25. -/
def withEnv : Expr [.int] .int :=
  .repeat (.litNat 2) (.lam (.mul (.var .zero) (.var (.succ .zero)))) (.litInt 1)

example : withEnv.eval (.cons 5 .nil) = 25 := rfl
example : lrun (ldepth withEnv) (lcost withEnv (.cons 5 .nil)) [.int 5]
    ((lcompile withEnv (topSlots 1)).getD []) = .cont [.int 25] 0 := rfl

/-- A step that is not a literal `lam`, or an arrow accumulator, is refused. -/
example : lcompile (Γ := [.arrow .int .int])
    (.repeat (.litNat 2) (.var .zero) (.litInt 1)) (topSlots 1) = none := rfl

/-! ### Malformed code traps instead of misbehaving -/

example : lexec 4 [] 5 [.op (.pushInt 1), .loop []] [] = .trap (.vm .typeMismatch) := rfl
example : lexec 4 [] 5 [.loop []] [] = .trap (.vm .stackUnderflow) := rfl
example : lexec 4 [] 5 [.op (.pushInt 1), .nip] [] = .trap (.vm .stackUnderflow) := rfl
example : lexec 4 [] 5 [.pick 0] [] = .trap (.vm .stackUnderflow) := rfl
example : lexec 1 [] 5 [.op (.pushInt 1), .pick 0] [] = .trap (.vm .stackOverflow) := rfl
-- a jump inside a loop body may not leave the body: not contained
example : lcontained [.loop [.jmp 1]] = false := rfl
example : lcontained [.loop [.jmp 0]] = true := rfl

/-! ### Identity loop: thread 11 seq 36 (kokuren-dot)

`repeat 7 (fun x => x) 0`.  Source total steps (`evalSteps`): 4 + 2 per
iteration = 18 (17 refused).  Loop VM: init 1 + count 1 + 7 * (pick 1
+ control 3) + exit 1 = 31, so the loop-free charge ratio
`⌊3 * 18 / 2⌋ = 27` is not enough here; 31 <= 2 * 18. -/
def idLoop : Expr [] .int :=
  .repeat (.litNat 7) (.lam (.var .zero)) (.litInt 0)

example : lcost idLoop .nil = 31 := rfl
example : lrun 2 31 [] ((lcompile idLoop (topSlots 0)).getD []) = .cont [.int 0] 0 := rfl
example : lrun 2 30 [] ((lcompile idLoop (topSlots 0)).getD []) = .outOfFuel := rfl
example : lrun 2 (3 * 18 / 2) [] ((lcompile idLoop (topSlots 0)).getD []) = .outOfFuel := rfl
example : ((evalSteps 17 idLoop .nil).map Prod.fst).isSome = false := by
  simp [idLoop, evalSteps, loopSteps]
example : ((evalSteps 18 idLoop .nil).map Prod.fst).isSome = true := by
  simp [idLoop, evalSteps, loopSteps]
