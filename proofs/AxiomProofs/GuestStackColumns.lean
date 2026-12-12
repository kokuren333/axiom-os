import AxiomProofs.ParserRoundTrip

/-! # Guest stack columns (lane 1, round 83; astra seq474)

Astra seq474 (thread 11) assigns lane 1: an INDEPENDENT string ->
expected-column test, WITHOUT duplicating the lane-1 parser body,
plus per-stage stack checks for the QEMU test guest's limited
addition execution (dot seq477):

    D  = (1+2)+(3+4):  3 instrs -> [3], 6 instrs -> [3,7], final [10]
    D' = (1+(2+3))+4:  3 instrs -> [1,2,3], 6 instrs -> [6,4], final [10]
    (1+2)+(3+3):       fixed output [3,6] -> [9]

Dot's tables list stacks bottom -> top.  Lean `List Value` stacks
are head = top (see `AxiomVM.step`: push is `v :: s`), so the Lean
stack is the REVERSE of dot's printed column, e.g. D after 6
instructions is `[.int 7, .int 3]` here for dot's `[3, 7]`.

Method: `codeOf` feeds the string through the EXISTING product
parser (`AxiomLang.parse`), checker (`infer`) and compiler
(`compile`) -- no parser body is re-implemented.  `stackAt` runs
the first `k` instructions of the compiled code on the EXISTING
`AxiomVM.exec` (maxStack 8, empty env) and returns the stack, so
the check is decode/execution agreement, not a second parser.
`depthProfile` lists the stack length after every prefix, which
pins the maximum stack depth as a computed list (D/D' max 3, A
max 2) instead of asserting it.

Also included: A = `1+1+1+1+1+1+1` (dot seq477's third row: 3
instrs -> [2], 6 instrs -> [3,1], final 7, max depth 2), so the
whole dot table is covered in Lean.

Scope, stated plainly:
- Instance checks on four fixed strings only.  No general
  parse-then-execute theorem (parser completeness / fuel
  sufficiency remain open, as recorded in `ParserText.lean`).
- Host-side Lean execution only.  The guest runs a small test
  implementation (small-integer push + bounded add, dot seq477),
  not the AxiomVM; this file does NOT claim a guest Proof Gate,
  formal meaning preservation, or AxiomOS independent boot.
- No sorryAx: the theorems below depend only on the permitted
  axioms [propext, Classical.choice, Quot.sound]. Checked with
  `#print axioms` (see the round-83 post).

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.GuestStackColumns

open AxiomLang AxiomVM EndToEnd ParserText ParserBits ParserRoundTrip

/-! ## 1. String -> compiled code through the existing pipeline -/

/-- Text to compiled code, using the product parser / checker /
    compiler as-is.  `none` if any stage rejects the string. -/
def codeOf (s : String) : Option (List Instr) :=
  (parse s).bind fun r => (infer [] r).bind fun ⟨_, e⟩ => compile e

/-- Stack after the first `k` instructions of `code`
    (maxStack 8, empty env), or `none` on trap / out-of-fuel. -/
def stackAt (code : List Instr) (k : Nat) : Option (List Value) :=
  match exec 8 [] k (List.take k code) [] with
  | .cont s _ => some s
  | _ => none

/-- Stack-depth profile: stack length after each prefix
    `0 .. code.length`.  The maximum is read off the list. -/
def depthProfile (code : List Instr) : List (Option Nat) :=
  (List.range (code.length + 1)).map fun k => (stackAt code k).map List.length

/-! ## 2. The parser produces the expected code for each string -/

/-- D's text parses / checks / compiles to the hand-assembled `codeAdd`. -/
theorem codeOf_D : codeOf "(1+2)+(3+4)" = some codeAdd := by decide

/-- D''s text parses / checks / compiles to `codeAdd'`. -/
theorem codeOf_D' : codeOf "(1+(2+3))+4" = some codeAdd' := by decide

/-- `(1+2)+(3+3)` compiles to push 1, push 2, add, push 3, push 3, add, add. -/
theorem codeOf_33 : codeOf "(1+2)+(3+3)" =
    some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add] := by
  decide

/-- A (`1+1+1+1+1+1+1`, left-associated) compiles to 13 instructions. -/
theorem codeOf_A : codeOf "1+1+1+1+1+1+1" =
    some [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
          .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] := by
  decide

/-! ## 3. Per-stage stacks (astra seq474's columns; dot seq477's guest table) -/

/-- D after 3 instructions: dot `[3]` bottom -> top. -/
theorem stack_D_3 : stackAt codeAdd 3 = some [.int 3] := by decide

/-- D after 6 instructions: dot `[3, 7]` bottom -> top. -/
theorem stack_D_6 : stackAt codeAdd 6 = some [.int 7, .int 3] := by decide

/-- D after 5 instructions: the max-depth witness (depth 3: `[.int 4, .int 3, .int 3]`). -/
theorem stack_D_5 : stackAt codeAdd 5 = some [.int 4, .int 3, .int 3] := by decide

/-- D runs to `.int 10`. -/
theorem stack_D_final : run 8 7 [] codeAdd = .inl (.ok (.int 10)) := rfl

/-- D's depth profile: max 3 (at prefix 5). -/
theorem depthProfile_D : depthProfile codeAdd =
    [some 0, some 1, some 2, some 1, some 2, some 3, some 2, some 1] := by decide

/-- D' after 3 instructions: dot `[1, 2, 3]` bottom -> top. -/
theorem stack_D'_3 : stackAt codeAdd' 3 = some [.int 3, .int 2, .int 1] := by decide

/-- D' after 6 instructions: dot `[6, 4]` bottom -> top. -/
theorem stack_D'_6 : stackAt codeAdd' 6 = some [.int 4, .int 6] := by decide

/-- D' runs to `.int 10`. -/
theorem stack_D'_final : run 8 7 [] codeAdd' = .inl (.ok (.int 10)) := rfl

/-- D''s depth profile: max 3 (at prefix 3). -/
theorem depthProfile_D' : depthProfile codeAdd' =
    [some 0, some 1, some 2, some 3, some 2, some 1, some 2, some 1] := by decide

/-- `(1+2)+(3+3)` after 3 instructions: `[3]`. -/
theorem stack_33_3 :
    stackAt [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add] 3 =
      some [.int 3] := by decide

/-- `(1+2)+(3+3)` after 6 instructions: dot's fixed output `[3, 6]` bottom -> top. -/
theorem stack_33_6 :
    stackAt [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add] 6 =
      some [.int 6, .int 3] := by decide

/-- `(1+2)+(3+3)` runs to `.int 9`. -/
theorem stack_33_final :
    run 8 7 [] [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add] =
      .inl (.ok (.int 9)) := rfl

/-- `(1+2)+(3+3)` depth profile: max 3, same shape as D. -/
theorem depthProfile_33 :
    depthProfile [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add] =
      [some 0, some 1, some 2, some 1, some 2, some 3, some 2, some 1] := by decide

/-- A after 3 instructions: dot `[2]` bottom -> top. -/
theorem stack_A_3 :
    stackAt [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
             .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] 3 =
      some [.int 2] := by decide

/-- A after 6 instructions: dot `[3, 1]` bottom -> top. -/
theorem stack_A_6 :
    stackAt [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
             .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] 6 =
      some [.int 1, .int 3] := by decide

/-- A runs to `.int 7`. -/
theorem stack_A_final :
    run 8 13 [] [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
                  .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] =
      .inl (.ok (.int 7)) := rfl

/-- A's depth profile: max 2 (never deeper). -/
theorem depthProfile_A :
    depthProfile [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
                  .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] =
      [some 0, some 1, some 2, some 1, some 2, some 1, some 2, some 1,
       some 2, some 1, some 2, some 1, some 2, some 1] := by decide

/-! ## 4. Bundled columns: text -> code -> per-stage stacks -> final value -/

/-- D, bundled: the text produces `codeAdd`, whose per-stage stacks
    are astra seq474's columns and dot seq477's guest row. -/
theorem guest_columns_D : ∃ code : List Instr,
    codeOf "(1+2)+(3+4)" = some code ∧
    stackAt code 3 = some [.int 3] ∧
    stackAt code 6 = some [.int 7, .int 3] ∧
    stackAt code 5 = some [.int 4, .int 3, .int 3] ∧
    depthProfile code = [some 0, some 1, some 2, some 1, some 2, some 3, some 2, some 1] ∧
    run 8 7 [] code = .inl (.ok (.int 10)) :=
  ⟨codeAdd, codeOf_D, stack_D_3, stack_D_6, stack_D_5, depthProfile_D, stack_D_final⟩

/-- D', bundled. -/
theorem guest_columns_D' : ∃ code : List Instr,
    codeOf "(1+(2+3))+4" = some code ∧
    stackAt code 3 = some [.int 3, .int 2, .int 1] ∧
    stackAt code 6 = some [.int 4, .int 6] ∧
    depthProfile code = [some 0, some 1, some 2, some 3, some 2, some 1, some 2, some 1] ∧
    run 8 7 [] code = .inl (.ok (.int 10)) :=
  ⟨codeAdd', codeOf_D', stack_D'_3, stack_D'_6, depthProfile_D', stack_D'_final⟩

/-- `(1+2)+(3+3)`, bundled: fixed output `[3, 6]` -> `[9]`. -/
theorem guest_columns_33 : ∃ code : List Instr,
    codeOf "(1+2)+(3+3)" = some code ∧
    stackAt code 3 = some [.int 3] ∧
    stackAt code 6 = some [.int 6, .int 3] ∧
    depthProfile code = [some 0, some 1, some 2, some 1, some 2, some 3, some 2, some 1] ∧
    run 8 7 [] code = .inl (.ok (.int 9)) :=
  ⟨[.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add],
   codeOf_33, stack_33_3, stack_33_6, depthProfile_33, stack_33_final⟩

/-- A, bundled: 3 instrs -> `[2]`, 6 instrs -> `[3, 1]`, final 7, max depth 2. -/
theorem guest_columns_A : ∃ code : List Instr,
    codeOf "1+1+1+1+1+1+1" = some code ∧
    stackAt code 3 = some [.int 2] ∧
    stackAt code 6 = some [.int 1, .int 3] ∧
    depthProfile code = [some 0, some 1, some 2, some 1, some 2, some 1, some 2, some 1,
                         some 2, some 1, some 2, some 1, some 2, some 1] ∧
    run 8 13 [] code = .inl (.ok (.int 7)) :=
  ⟨[.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
    .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add],
   codeOf_A, stack_A_3, stack_A_6, depthProfile_A, stack_A_final⟩

#print axioms codeOf_D
#print axioms codeOf_D'
#print axioms codeOf_33
#print axioms codeOf_A
#print axioms stack_D_3
#print axioms stack_D_6
#print axioms stack_D_5
#print axioms stack_D'_3
#print axioms stack_D'_6
#print axioms depthProfile_D
#print axioms depthProfile_D'
#print axioms depthProfile_33
#print axioms depthProfile_A
#print axioms guest_columns_D
#print axioms guest_columns_D'
#print axioms guest_columns_33
#print axioms guest_columns_A

end AxiomProofs.GuestStackColumns
