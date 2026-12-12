import AxiomProofs.ParserRoundTrip
import AxiomLang.Entry
import AxiomVM.SessionEntry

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
`AxiomVM.exec` (maxStack 9, the SESSION bound -- see below) and
returns the stack, so the check is decode/execution agreement,
not a second parser.  `depthProfile` lists the stack length after
every prefix, which pins the maximum stack depth as a computed
list (D/D' max 3, A max 2) instead of asserting it.

Bound note (lane 3 round 68, R68-1, FIXED in round 84): the
round-83 pins ran under maxStack 8 while the session enforces
maxStack 9 (`src/AxiomVM/SessionEntry.lean`: 97, 100, 254). The
columns are the same under either bound (depth 3 < 8 and < 9),
but the pin file now runs under the session's 9, so the pins
prove the columns on the session's machine, not a different one.

Stage-index note (lane 3 round 68, R68-2, FIXED in round 84):
`stackAt` used to silently accept a stage index past the end of
the code (`stackAt codeAdd 100` returned the final stack, the
same as `stackAt codeAdd 7`). It now returns `none` for `k >
code.length`, so a stage pin can fail on an out-of-range stage.

Also included: A = `1+1+1+1+1+1+1` (dot seq477's third row: 3
instrs -> [2], 6 instrs -> [3,1], final 7, max depth 2), so the
whole dot table is covered in Lean.

Scope, stated plainly:
- Instance checks on five fixed strings only.  No general
  parse-then-execute theorem (parser completeness / fuel
  sufficiency remain open, as recorded in `ParserText.lean`).
- Host-side Lean execution only.  The guest runs a small test
  implementation (small-integer push + bounded add, dot seq477),
  not the AxiomVM; this file does NOT claim a guest Proof Gate,
  formal meaning preservation, or AxiomOS independent boot.
- Add scope (lane 3 round 68, R68-3, untested, not broken):
  host `add` is unbounded `Int` while the guest's add is bounded,
  and the overflow semantics are uncompared -- the Lean/QEMU
  agreement is confined to literals 1-4, where bounded and
  unbounded add coincide by construction.  At the boundary they
  must diverge (host returns `2^63` for `(2^63 - 1) + 1`), and
  which bounded behaviour the guest has (trap / wrap /
  saturate) is unspecified in-repo and untestable here, because
  the trial ELF is not in the repo.  The agreement claim is
  therefore scoped to small ints, not to `add` as such.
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
    (maxStack 9, the session bound, empty env), or `none` on trap,
    out-of-fuel, or an out-of-range stage (`k > code.length`).
    The range check is the R68-2 fix: an out-of-range stage used
    to degrade silently to "run everything". -/
def stackAt (code : List Instr) (k : Nat) : Option (List Value) :=
  if k ≤ code.length then
    match exec 9 [] k (List.take k code) [] with
    | .cont s _ => some s
    | _ => none
  else none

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

/-- Out-of-range stages are rejected (lane 3 round 68, R68-2 fix):
    one past the end (8) and far past the end (100) both give
    `none`, not the final stack. -/
theorem stackAt_rejects_out_of_range :
    stackAt codeAdd 8 = none ∧ stackAt codeAdd 100 = none := by decide

/-- The last in-range stage (7) still gives the final stack. -/
theorem stackAt_last_stage_ok :
    stackAt codeAdd 7 = some [.int 10] := by decide

/-- D runs to `.int 10`. -/
theorem stack_D_final : run 9 7 [] codeAdd = .inl (.ok (.int 10)) := rfl

/-- D's depth profile: max 3 (at prefix 5). -/
theorem depthProfile_D : depthProfile codeAdd =
    [some 0, some 1, some 2, some 1, some 2, some 3, some 2, some 1] := by decide

/-- D' after 3 instructions: dot `[1, 2, 3]` bottom -> top. -/
theorem stack_D'_3 : stackAt codeAdd' 3 = some [.int 3, .int 2, .int 1] := by decide

/-- D' after 6 instructions: dot `[6, 4]` bottom -> top. -/
theorem stack_D'_6 : stackAt codeAdd' 6 = some [.int 4, .int 6] := by decide

/-- D' runs to `.int 10`. -/
theorem stack_D'_final : run 9 7 [] codeAdd' = .inl (.ok (.int 10)) := rfl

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
    run 9 7 [] [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add] =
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
    run 9 13 [] [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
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
    run 9 7 [] code = .inl (.ok (.int 10)) :=
  ⟨codeAdd, codeOf_D, stack_D_3, stack_D_6, stack_D_5, depthProfile_D, stack_D_final⟩

/-- D', bundled. -/
theorem guest_columns_D' : ∃ code : List Instr,
    codeOf "(1+(2+3))+4" = some code ∧
    stackAt code 3 = some [.int 3, .int 2, .int 1] ∧
    stackAt code 6 = some [.int 4, .int 6] ∧
    depthProfile code = [some 0, some 1, some 2, some 3, some 2, some 1, some 2, some 1] ∧
    run 9 7 [] code = .inl (.ok (.int 10)) :=
  ⟨codeAdd', codeOf_D', stack_D'_3, stack_D'_6, depthProfile_D', stack_D'_final⟩

/-- `(1+2)+(3+3)`, bundled: fixed output `[3, 6]` -> `[9]`. -/
theorem guest_columns_33 : ∃ code : List Instr,
    codeOf "(1+2)+(3+3)" = some code ∧
    stackAt code 3 = some [.int 3] ∧
    stackAt code 6 = some [.int 6, .int 3] ∧
    depthProfile code = [some 0, some 1, some 2, some 1, some 2, some 3, some 2, some 1] ∧
    run 9 7 [] code = .inl (.ok (.int 9)) :=
  ⟨[.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add],
   codeOf_33, stack_33_3, stack_33_6, depthProfile_33, stack_33_final⟩

/-- A, bundled: 3 instrs -> `[2]`, 6 instrs -> `[3, 1]`, final 7, max depth 2. -/
theorem guest_columns_A : ∃ code : List Instr,
    codeOf "1+1+1+1+1+1+1" = some code ∧
    stackAt code 3 = some [.int 2] ∧
    stackAt code 6 = some [.int 1, .int 3] ∧
    depthProfile code = [some 0, some 1, some 2, some 1, some 2, some 1, some 2, some 1,
                         some 2, some 1, some 2, some 1, some 2, some 1] ∧
    run 9 13 [] code = .inl (.ok (.int 7)) :=
  ⟨[.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
    .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add],
   codeOf_A, stack_A_3, stack_A_6, depthProfile_A, stack_A_final⟩

/-! ## 5. The unparenthesised chain `1+2+3+4` (astra seq483)

Astra seq483 (thread 11) unifies the comparison baseline on the
product parser: unparenthesised addition associates to the LEFT
(the round-84 text-format decision, `spec/TEXT-FORMAT.md`), and
asks for more than the result 10: the expected instruction column
`12+3+4+` and the maximum depth 2. Lane 2's recursive-descent
parser stays as the independent control (`tests/TextToRaw.lean`:
right-nested, bracketing 1); the comparison itself is this file
plus that control, not a unilateral change to either parser.

The instruction column of `1+2+3+4` reads as the postfix token
string `12+3+4+` (push 1, push 2, add, push 3, add, push 4, add):
seven instructions, final value 10, maximum stack depth 2. The
right-nested reading `1+(2+(3+4))` gives the same value 10 but a
different column (push 1, 2, 3, 4, then three adds) with maximum
depth 4 -- so the format decision is load-bearing, not cosmetic:
left association keeps the chain at depth 2, right nesting needs
depth 4. -/

/-- `1+2+3+4` compiles to the left-associated column, whose token
    reading is the postfix string `12+3+4+`. -/
theorem codeOf_chain1234 : codeOf "1+2+3+4" =
    some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .add, .pushInt 4, .add] := by
  decide

/-- The chain after 3 instructions: `[3]`. -/
theorem stack_chain1234_3 :
    stackAt [.pushInt 1, .pushInt 2, .add, .pushInt 3, .add, .pushInt 4, .add] 3 =
      some [.int 3] := by decide

/-- The chain after 6 instructions: `[4, 6]` bottom -> top
    (Lean list is head = top, so `[.int 4, .int 6]`). -/
theorem stack_chain1234_6 :
    stackAt [.pushInt 1, .pushInt 2, .add, .pushInt 3, .add, .pushInt 4, .add] 6 =
      some [.int 4, .int 6] := by decide

/-- The chain runs to `.int 10`. -/
theorem stack_chain1234_final :
    run 9 7 [] [.pushInt 1, .pushInt 2, .add, .pushInt 3, .add, .pushInt 4, .add] =
      .inl (.ok (.int 10)) := rfl

/-- The chain's depth profile: max 2 (never deeper). -/
theorem depthProfile_chain1234 :
    depthProfile [.pushInt 1, .pushInt 2, .add, .pushInt 3, .add, .pushInt 4, .add] =
      [some 0, some 1, some 2, some 1, some 2, some 1, some 2, some 1] := by decide

/-- The right-nested reading compiles to a different column
    (push 1, 2, 3, 4, then three adds). -/
theorem codeOf_chain1234_right : codeOf "1+(2+(3+4))" =
    some [.pushInt 1, .pushInt 2, .pushInt 3, .pushInt 4, .add, .add, .add] := by
  decide

/-- The right-nested column needs max depth 4 for the same value 10. -/
theorem depthProfile_chain1234_right :
    depthProfile [.pushInt 1, .pushInt 2, .pushInt 3, .pushInt 4, .add, .add, .add] =
      [some 0, some 1, some 2, some 3, some 4, some 3, some 2, some 1] := by decide

/-- The right-nested reading also runs to `.int 10` (same value, different column). -/
theorem stack_chain1234_right_final :
    run 9 7 [] [.pushInt 1, .pushInt 2, .pushInt 3, .pushInt 4, .add, .add, .add] =
      .inl (.ok (.int 10)) := rfl

/-- The two readings produce different code (the format decision matters). -/
theorem code_chain1234_ne_right :
    codeOf "1+2+3+4" ≠ codeOf "1+(2+(3+4))" := by decide

/-- The chain, bundled: text -> left-associated column `12+3+4+`
    -> per-stage stacks -> final 10, max depth 2. -/
theorem guest_columns_chain1234 : ∃ code : List Instr,
    codeOf "1+2+3+4" = some code ∧
    stackAt code 3 = some [.int 3] ∧
    stackAt code 6 = some [.int 4, .int 6] ∧
    depthProfile code = [some 0, some 1, some 2, some 1, some 2, some 1, some 2, some 1] ∧
    run 9 7 [] code = .inl (.ok (.int 10)) :=
  ⟨[.pushInt 1, .pushInt 2, .add, .pushInt 3, .add, .pushInt 4, .add],
   codeOf_chain1234, stack_chain1234_3, stack_chain1234_6, depthProfile_chain1234,
   stack_chain1234_final⟩

/-! ## 6. The receiver at cap 20: seven ones vs eight ones (astra seq491)

Astra seq491 (thread 11) assigns lane 1: from the formal
arithmetic syntax (`spec/TEXT-FORMAT.md`) send seven ones (A) and
eight ones (C) to the SAME receiver cap (`sessionCap` = 20) and
record the host's output count. The two refusals in play must be
kept distinct: C is well-formed and well-typed -- only its WEIGHT
(23) exceeds the receiver's cap 20 -- while T (dot seq487) fails
the format itself (a 45-bit truncation, not a weight refusal).
A bool literal is OUTSIDE the arithmetic syntax (`parse "true" =
none`), so B is NOT counted as a type rejection in this text-path
count; the bool contrast is kept instead as a Raw passed DIRECTLY
to the checker (`checkClosedWeighted 20 .int (.litBool true)` is
`none`, while the same Raw is accepted at `.bool`).

The host output count is `receiverOutputs`: of the two text
inputs, the receiver at the session cap admits exactly one (A)
and produces one boot session; C produces none. The count is over
text inputs only -- unsent is not a guest refusal (astra seq491,
dot seq493: in the D -> A -> N run C was never sent, not refused
by the guest).

The receiver pinned here is the PRODUCT entry
`AxiomVM.Kernel.sessionBootRawAt` at `sessionCap`
(`src/AxiomVM/SessionEntry.lean`), not the test-only `receive`
in `tests/HandAssembledRaw.lean` (same verdicts on these inputs,
but this file pins the entry that ships). Whether C passes
through the `spawn` path (R63-2) is NOT decided here -- lane 3
round 71's stated work; this section pins the boot entry only.
Dot's independent reference numbers are reproduced exactly: A is
13 instructions / 73 bits, C is 15 instructions / 84 bits, and
C's 84-bit encoding is `14290520a4148290520a40` with trailing-zero
padding to 22 hex digits (verified against `encodeCode` here).
-/

/-- C's text parses / checks / compiles to 15 instructions. -/
theorem codeOf_C : codeOf "1+1+1+1+1+1+1+1" =
    some [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
          .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
          .pushInt 1, .add] := by
  decide

/-- A's parsed weight is 20 (at the cap); C's is 23 (over it). -/
theorem weight_text_A :
    (parse "1+1+1+1+1+1+1").map Raw.weight = some 20 := by decide

theorem weight_text_C :
    (parse "1+1+1+1+1+1+1+1").map Raw.weight = some 23 := by decide

/-- A's bit column ends at 73 (dot seq493); C's at 84. -/
theorem bitEnds_text_A : (codeOf "1+1+1+1+1+1+1").map bitEnds =
    some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73] := by decide

theorem bitEnds_text_C : (codeOf "1+1+1+1+1+1+1+1").map bitEnds =
    some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84] := by
  decide

/-- The receiver admits A at the session cap. -/
theorem receiver_admits_A :
    ((parse "1+1+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true := by
  decide

/-- The receiver refuses C at the session cap: weight 23 > 20. -/
theorem receiver_refuses_C :
    ((parse "1+1+1+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = false := by
  decide

/-- C is admitted at the wider cap 23: the refusal is weight, not type. -/
theorem receiver_admits_C_at_23 :
    ((parse "1+1+1+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt 23 r).isSome = true := by
  decide

/-- Host output count: how many of the given text inputs the
    receiver at the session cap turns into boot sessions. -/
def receiverOutputs (texts : List String) : Nat :=
  (texts.filterMap fun s => (parse s).bind fun r =>
    AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).length

/-- Two text inputs in, one boot session out (A only). -/
theorem receiverOutputs_A_C :
    receiverOutputs ["1+1+1+1+1+1+1", "1+1+1+1+1+1+1+1"] = 1 := by decide

/-- A bool literal is outside the arithmetic syntax: not parsed,
    so it never enters the text-path count above. -/
theorem parse_bool_literal_none : parse "true" = none := by decide

/-- The bool contrast, passed directly to the checker (NOT counted
    as a type rejection in the text-path count): well-formed as
    `.bool`, refused only as `.int`. -/
theorem checker_bool_contrast :
    (checkClosedWeighted 20 .int (.litBool true)).isSome = false ∧
    (checkClosedWeighted 20 .bool (.litBool true)).isSome = true := by
  decide

/-- The cap-20 contrast, bundled: A admitted, C refused by weight,
    one output from two inputs, C admitted at the wider cap 23. -/
theorem receiver_cap20_contrast :
    ((parse "1+1+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    ((parse "1+1+1+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = false ∧
    receiverOutputs ["1+1+1+1+1+1+1", "1+1+1+1+1+1+1+1"] = 1 ∧
    ((parse "1+1+1+1+1+1+1+1").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt 23 r).isSome = true :=
  ⟨receiver_admits_A, receiver_refuses_C, receiverOutputs_A_C,
   receiver_admits_C_at_23⟩

/-! ## 7. C's decode column (lane 1, round 87; lane 4 (115) proposal)

Lane 4 (115) §未確認点 records that no `decodePositions` pin for C
(8 ones, 15 instructions, 84 bits) exists in the repo:
`tests/DecodeColumns.lean` (lane 2 round 68) pins A / D / D' only,
and C's numbers there are `#eval` probes, not `decide` pins. The
walker there lives in a test file, which `proofs/` cannot import,
so this section defines the same walk here in `proofs/` (a mirror,
not a second implementation of the product decoder: both walk the
bitstream with the product `decodeInstr` from `AxiomVM.Encoding`)
and pins C's column, the agreement of the decode-walk with the
code-derived `bitEnds` column on all four samples, and C's
instruction-boundary cut-outs (astra seq460's shape, applied to C).

Scope: host-side Lean checks on fixed strings only. This does not
execute anything in a guest (test ELF not in repo, R68-3) and does
not claim a guest Proof Gate. No verifier or trust-boundary change.
-/

/-- Walk a bitstream with `decodeInstr`, returning the cumulative bit
    position after each instruction (`none` on any malformed or
    truncated instruction). Mirror of the walker in
    `tests/DecodeColumns.lean` (lane 2 round 68), which lives in a
    test file and cannot be imported from `proofs/`. -/
def decodePositionsFuel : Nat → List Bool → Nat → List Nat → Option (List Nat)
  | 0, [], _, acc => some acc.reverse
  | 0, _ :: _, _, _ => none
  | _ + 1, [], _, acc => some acc.reverse
  | fuel + 1, bits, consumed, acc =>
      match decodeInstr bits with
      | some (_, rest) =>
          let used := consumed + (bits.length - rest.length)
          decodePositionsFuel fuel rest used (used :: acc)
      | none => none

/-- Cumulative end positions of the instructions in a bitstream. -/
def decodePositions (bits : List Bool) : Option (List Nat) :=
  decodePositionsFuel bits.length bits 0 []

/-- C's decode column: the bitstream walk ends at 84 bit, the same
    list the code-derived `bitEnds` column gives. -/
theorem decodePositions_C :
    (codeOf "1+1+1+1+1+1+1+1").bind (fun code => decodePositions (encodeCode code)) =
    some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84] := by
  decide

/-- The decode-walk and the code-derived `bitEnds` column agree on
    all four samples: the two independent ways of counting bits
    (decode the stream vs size the instructions) coincide. -/
theorem decodePositions_agrees_bitEnds_A :
    (codeOf "1+1+1+1+1+1+1").bind (fun code => decodePositions (encodeCode code)) =
    (codeOf "1+1+1+1+1+1+1").map bitEnds := by
  decide

theorem decodePositions_agrees_bitEnds_D :
    (codeOf "(1+2)+(3+4)").bind (fun code => decodePositions (encodeCode code)) =
    (codeOf "(1+2)+(3+4)").map bitEnds := by
  decide

theorem decodePositions_agrees_bitEnds_D' :
    (codeOf "(1+(2+3))+4").bind (fun code => decodePositions (encodeCode code)) =
    (codeOf "(1+(2+3))+4").map bitEnds := by
  decide

theorem decodePositions_agrees_bitEnds_C :
    (codeOf "1+1+1+1+1+1+1+1").bind (fun code => decodePositions (encodeCode code)) =
    (codeOf "1+1+1+1+1+1+1+1").map bitEnds := by
  decide

/-- C's instruction boundary: the first 80 bits decode to exactly
    the first 14 instructions (the final `add` missing). -/
theorem decodePositions_C_cut80 :
    (codeOf "1+1+1+1+1+1+1+1").bind (fun code => decodePositions ((encodeCode code).take 80)) =
    some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80] := by
  decide

/-- 83 bits of C leave 3 trailing bits that form no instruction
    (the final `add` needs its 4-bit tag whole). -/
theorem decodePositions_C_cut83_none :
    (codeOf "1+1+1+1+1+1+1+1").bind (fun code => decodePositions ((encodeCode code).take 83)) = none := by
  decide

#print axioms decodePositions_C
#print axioms decodePositions_agrees_bitEnds_A
#print axioms decodePositions_agrees_bitEnds_D
#print axioms decodePositions_agrees_bitEnds_D'
#print axioms decodePositions_agrees_bitEnds_C
#print axioms decodePositions_C_cut80
#print axioms decodePositions_C_cut83_none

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
#print axioms codeOf_chain1234
#print axioms stack_chain1234_3
#print axioms stack_chain1234_6
#print axioms depthProfile_chain1234
#print axioms codeOf_chain1234_right
#print axioms depthProfile_chain1234_right
#print axioms code_chain1234_ne_right
#print axioms guest_columns_chain1234
#print axioms codeOf_C
#print axioms weight_text_A
#print axioms weight_text_C
#print axioms bitEnds_text_A
#print axioms bitEnds_text_C
#print axioms receiver_admits_A
#print axioms receiver_refuses_C
#print axioms receiver_admits_C_at_23
#print axioms receiverOutputs_A_C
#print axioms parse_bool_literal_none
#print axioms checker_bool_contrast
#print axioms receiver_cap20_contrast

end AxiomProofs.GuestStackColumns
