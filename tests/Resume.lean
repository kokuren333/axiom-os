import AxiomVM.Resume

/-!
Lane 5 tests: frame-sliced resumable execution (thread 13, axiom-engine).

The host gives the judgement core a fuel slice per frame.  These
examples check, on concrete code, what `runSlices_eq` proves in
general: the split of the fuel does not change the result.
-/

open AxiomLang AxiomVM

/-- `repeat 5 (fun x => x + 3) 0`, exact path cost 33. -/
def sum5 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)

def sum5Code : List LInstr := (lcompile sum5 (topSlots 0)).getD []

example : lcost sum5 .nil = 33 := rfl

-- one call with the whole budget
example : runSlices 3 [] [33] sum5Code [] = .done [.int 15] 0 := rfl
-- three frames 10 + 10 + 13 = 33: same result and same leftover fuel
example : runSlices 3 [] [10, 10, 13] sum5Code [] = .done [.int 15] 0 := rfl
-- 33 frames of one step each
example : runSlices 3 [] (List.replicate 33 1) sum5Code [] = .done [.int 15] 0 := rfl
-- empty frames in between change nothing
example : runSlices 3 [] [0, 20, 0, 0, 13, 0] sum5Code [] = .done [.int 15] 0 := rfl
-- leftover fuel is the total minus the cost, however it is split
example : runSlices 3 [] [20, 20] sum5Code [] = .done [.int 15] 7 := rfl
example : runSlices 3 [] [40] sum5Code [] = .done [.int 15] 7 := rfl

-- one step short in total: the run yields, it does not finish
example : ((runSlices 3 [] [10, 10, 12] sum5Code []).toOutcome) = .outOfFuel := rfl
-- the yielded state after 32 steps is the same however the 32 were split
example : runSlices 3 [] [10, 10, 12] sum5Code [] = runSlices 3 [] [32] sum5Code [] := rfl
example : runSlices 3 [] [16, 16] sum5Code [] = runSlices 3 [] [32] sum5Code [] := rfl
-- and one more step from that state finishes with the value
example : (runSlices 3 [] [32] sum5Code []).resume 3 [] 1 = .done [.int 15] 0 := rfl

-- the yielded state is real machine state: after 2 steps the accumulator
-- 0 and the count 5 are on the stack and the next instruction is the loop
example : ∃ c, runSlices 3 [] [2] sum5Code [] = .yield (.loop c :: []) [.nat 5, .int 0] := ⟨_, rfl⟩

-- the identity loop of thread 11 seq 36 (lcost 31), split at every odd point
def idLoop : Expr [] .int :=
  .repeat (.litNat 7) (.lam (.var .zero)) (.litInt 0)
def idLoopCode : List LInstr := (lcompile idLoop (topSlots 0)).getD []
example : lcost idLoop .nil = 31 := rfl
example : runSlices 2 [] [31] idLoopCode [] = .done [.int 0] 0 := rfl
example : runSlices 2 [] [1, 3, 5, 7, 9, 6] idLoopCode [] = .done [.int 0] 0 := rfl
example : (runSlices 2 [] [1, 3, 5, 7, 9, 5] idLoopCode []).toOutcome = .outOfFuel := rfl

-- traps pass through slicing unchanged, with their machine-readable reason
example : runSlices 3 [] [1, 1, 1] sum5Code [] =
    runSlices 3 [] [3] sum5Code [] := rfl
example : runSlices 2 [] [5, 5] sum5Code [] = .trap (.vm .stackOverflow) := rfl
example : runSlices 4 [] [1, 1, 1] [.op (.pushInt 1), .loop []] [] =
    .trap (.vm .typeMismatch) := rfl
example : runSlices 4 [] [1, 1] [.op (.pushInt 1), .jmp 5] [] = .trap .badJump := rfl
-- a trap reached in a later frame keeps the trap; extra frames are ignored
example : runSlices 4 [] [1, 0, 1, 7, 7] [.op (.pushInt 1), .loop []] [] =
    .trap (.vm .typeMismatch) := rfl

-- the general theorem, instantiated: any slices summing to >= 33 give 15
example (ks : List Nat) (h : 33 ≤ ks.sum) :
    (runSlices 3 [] ks sum5Code []).toOutcome = .cont [.int 15] (ks.sum - 33) :=
  runSlices_correct sum5 .nil rfl rfl rfl 3 (by decide) ks h
