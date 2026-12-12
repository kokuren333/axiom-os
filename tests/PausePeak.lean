import AxiomProofs.SelectSteps
import AxiomProofs.Bounded
import AxiomProofs.KernelSlices
import AxiomProofs.ResumeProvenance

/-! Lane 5 regression tests: astra's thread 11 seq 103 item 3
    (reproduced by dot, seq 105).

    Two programs with the same gate weight, the same source budget and
    magnitude cap, and the same select-VM budget pair end with the same
    value.  At the pause after 5 instructions, the top of the stack is
    0 for one and 9 for the other.  Following astra's condition, the
    final value and the largest value at any pause are tested
    separately.  These tests pin current behaviour: nothing in the
    gate, the VM or the restore check bounds values at a pause.  They
    do not claim that this is acceptable; a pause-point bound is a
    separate proposal that needs approval. -/

open AxiomLang AxiomVM AxiomVM.Kernel AxiomVM.Kernel.ResumeProvenance

/-- `if true then 0 else (3 - 3)` -/
def ppSub : Expr [] .int :=
  .ite (.litBool true) (.litInt 0) (.sub (.litInt 3) (.litInt 3))
/-- `if true then 0 else (3 * 3)` -/
def ppMul : Expr [] .int :=
  .ite (.litBool true) (.litInt 0) (.mul (.litInt 3) (.litInt 3))

private def ppInt : Option (AxiomLang.Value .int) → Option Int
  | some (.int n) => some n
  | none => none

-- same weight; gate 12 admits both; budget 3, cap 3 gives 0 for both
example : ppSub.erase.weight = 12 ∧ ppMul.erase.weight = 12 := ⟨rfl, rfl⟩
example : (checkClosedWeighted 12 .int ppSub.erase).isSome = true := by decide
example : (checkClosedWeighted 12 .int ppMul.erase).isSome = true := by decide
example : ppInt ((evalBounded 3 3 ppSub .nil).map Prod.fst) = some 0 := by
  simp [ppSub, ppInt, evalBounded, checkMagnitude, Value.magnitude]
example : ppInt ((evalBounded 3 3 ppMul .nil).map Prod.fst) = some 0 := by
  simp [ppMul, ppInt, evalBounded, checkMagnitude, Value.magnitude]
-- the source never evaluates the else branch, so cap 0 also accepts
example : ppInt ((evalBounded 0 3 ppMul .nil).map Prod.fst) = some 0 := by
  simp [ppMul, ppInt, evalBounded, checkMagnitude, Value.magnitude]

-- same select-VM budget pair; the VM computes both branches
example : budget ppSub = some (6, 4) ∧ budget ppMul = some (6, 4) := ⟨rfl, rfl⟩
def ppSubCode : List Instr := [.pushBool true, .pushInt 0, .pushInt 3, .pushInt 3, .sub, .select]
def ppMulCode : List Instr := [.pushBool true, .pushInt 0, .pushInt 3, .pushInt 3, .mul, .select]
example : compile ppSub = some ppSubCode := rfl
example : compile ppMul = some ppMulCode := rfl

-- final value: quantum 6 at once, and quantum 5 then 1, both end at 0
example : execPartial 4 [] 6 ppSubCode [] = .done [.int 0] 6 := rfl
example : execPartial 4 [] 6 ppMulCode [] = .done [.int 0] 6 := rfl
example : execPartial 4 [] 5 ppSubCode [] =
    .suspended [.select] [.int 0, .int 0, .bool true] 5 := rfl
example : execPartial 4 [] 5 ppMulCode [] =
    .suspended [.select] [.int 9, .int 0, .bool true] 5 := rfl
example : execPartial 4 [] 1 [.select] [.int 0, .int 0, .bool true] = .done [.int 0] 1 := rfl
example : execPartial 4 [] 1 [.select] [.int 9, .int 0, .bool true] = .done [.int 0] 1 := rfl
-- 5 then 1 is the same as 6 at once (execPartial_add)
example : execPartial 4 [] (5 + 1) ppMulCode [] =
    (execPartial 4 [] 5 ppMulCode []).resumeWith 4 [] 1 :=
  execPartial_add 4 [] 5 1 ppMulCode []

/-- Largest integer magnitude on a stack. -/
def ppStackPeak (s : List Value) : Nat :=
  s.foldl (fun m v => match v with | .int n => max m n.natAbs | _ => m) 0

/-- Largest integer magnitude on the stack at any pause after
    `0 … n` instructions from an empty stack. -/
def ppPausePeak (ms : Nat) (code : List Instr) (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun m k =>
    match execPartial ms [] k code [] with
    | .done s _ => max m (ppStackPeak s)
    | .suspended _ s _ => max m (ppStackPeak s)
    | .trapped _ _ => m) 0

-- the largest value at a pause differs: 3 versus 9 (source cap is 3)
example : ppPausePeak 4 ppSubCode 6 = 3 := by decide
example : ppPausePeak 4 ppMulCode 6 = 9 := by decide
-- the final values alone do not show it
example : ppStackPeak [.int 0] = 0 := by decide

-- a saved state at the pause holds 9, and every restore check accepts it
def ppProc (code : List Instr) (stack : List Value) : Process :=
  { pid := 1, code, env := [], stack, caps := [], maxStack := 4 }
def ppState (ps : List Process) : KernelState :=
  { ready := ps, finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 1 }
def ppMul0 : Process := ppProc ppMulCode []
def ppMulPaused : Process := ppProc [.select] [.int 9, .int 0, .bool true]
example : (tick 5 (ppState [ppMul0])).ready = [ppMulPaused] := by decide
example : checkRestoreBoot 1 1 (ppState [ppMulPaused]) = true := by decide
-- it is a real continuation of the audited start, so provenance accepts it too
example : checkRestoreFrom 1 1 (ppState [ppMul0]) (ppState [ppMulPaused]) = true := by decide
