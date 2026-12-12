import AxiomVM.Encoding
import AxiomProofs.GuestStackColumns

/-! Lane 3 round 76: non-zero phantom tails — the decoder accepts
    trailing bits that form ANY instruction, and the extension changes
    what the program computes (R76-1, R76-2, executed).

    Round 73 (R73-2) found that 5 trailing ZERO bits append a phantom
    `.pushNat 0`, and lane 2 round 78 pinned the zero-tail window
    (k = 1..10: accepted iff k is a multiple of 5). Round 75 extended
    the zero window to k = 15. All of that work varied only the LENGTH
    of an all-zero tail. This file varies the BITS.

    What the product decoder actually does with a tail is: decode it
    as instructions. Any tail that is a complete instruction sequence
    is silently appended to the program — this is a direct instance of
    the proven round-trip theorem `decodeCode_encodeCode`, so the
    decoder is correct as a decoder. The hole is in the FORMAT: there
    is no terminator or length, so the receiver cannot tell the
    intended program from any extension of it. Two consequences,
    both `decide`-pinned on the product definitions (`decodeCode` /
    `decodePositions` / `runEncoded` from `src/AxiomVM/Encoding.lean`,
    C's bitstream from the product parser via `codeOf`):

    1. The minimal phantom tail is FOUR bits, not five. The 4-bit
       `.add` tag (`0100`) appended to C's 84-bit encoding decodes as
       `codeC ++ [.add]`. Six of the sixteen possible 4-bit tails
       decode to a phantom instruction (add/sub/mul/lt/eqNat/select);
       the other ten are rejected (four incomplete immediates, six
       unassigned tags). The zero-tail window (multiples of 5) is a
       special case of this rule, not the rule itself.

    2. Phantom tails change the OBSERVABLE outcome — they were never
       benign. C alone runs to value 8. C plus the 4-bit `.add` tail
       traps with `Trap.stackUnderflow` (one value on the stack).
       C plus a 15-bit tail (`.pushInt 5`, then `.add`) runs to value
       13. Even the round-73 zero phantom changes the outcome: C plus
       5 zero bits ends with a two-element stack and reports
       `Trap.badFinalStack`, not value 8. A receiver that decodes the
       wire form and runs it gets a different answer (or a trap) from
       the sender's program, with no error at the decode step.

    Scope: host-side Lean checks on fixed strings only (Lean 4.36.0).
    No `src/` change, no verifier or trust-boundary change. Decode
    pins are `decide`; run pins are `rfl` — `decide` cannot apply to
    `runEncoded` outcomes because Lean core provides no `DecidableEq`
    instance for `Except` (verified in a probe: `#synth DecidableEq
    (Except Trap Value ⊕ Unit)` fails), while `rfl` kernel-checks the
    same equalities with no `sorryAx`. The guest side (R73-2, still
    open): how dot's guest decodes the 88-bit wire form is
    repo-external (R68-3) and is not tested here.
-/

open AxiomLang AxiomVM
open AxiomProofs.GuestStackColumns

set_option maxRecDepth 10000

/-- Control: C alone runs to value 8 (maxStack 9, fuel 100). -/
theorem run_C_value8_76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => runEncoded 9 100 [] (encodeCode code))
      = some (Sum.inl (Except.ok (Value.int 8))) := by
  rfl

/-- R76-1: a 4-bit `.add` tail appends a phantom `.add` to C. -/
theorem decode_tail_add76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, true, false, false]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.add]) := by
  decide

/-- R76-1: a 4-bit `.sub` tail appends a phantom `.sub` to C. -/
theorem decode_tail_sub76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, true, false, true]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.sub]) := by
  decide

/-- R76-1: a 4-bit `.mul` tail appends a phantom `.mul` to C. -/
theorem decode_tail_mul76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, true, true, false]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.mul]) := by
  decide

/-- R76-1: a 4-bit `.lt` tail appends a phantom `.lt` to C. -/
theorem decode_tail_lt76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, true, true, true]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.lt]) := by
  decide

/-- R76-1: a 4-bit `.eqNat` tail appends a phantom `.eqNat` to C. -/
theorem decode_tail_eqNat76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, false, false, false]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.eqNat]) := by
  decide

/-- R76-1: a 4-bit `.select` tail appends a phantom `.select` to C. -/
theorem decode_tail_select76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, false, false, true]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.select]) := by
  decide

/-- R76-2: the four tags that take an immediate (pushNat `0000`,
    pushInt `0001`, pushBool `0010`, load `0011`) reject a bare
    4-bit tail — the immediate is truncated. -/
theorem decode_tail_incomplete76 :
    ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, false, false, false])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, false, false, true])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, false, true, false])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, false, true, true])) = none) := by
  decide

/-- R76-2: the six unassigned 4-bit tags (`1010`–`1111`) are all
    rejected. Together with the six accepted tags and the four
    incomplete ones, this completes the 16-way classification:
    6 accept, 10 reject. -/
theorem decode_tail_unassigned76 :
    ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, false, true, false])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, false, true, true])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, true, false, false])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, true, false, true])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, true, true, false])) = none)
    ∧ ((codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [true, true, true, true])) = none) := by
  decide

/-- R76-1: C plus the 4-bit `.add` tail traps (`stackUnderflow`:
    one value on the stack) where C alone runs to 8. -/
theorem run_tail_add_traps76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => runEncoded 9 100 [] (encodeCode code ++ [false, true, false, false]))
      = some (Sum.inl (Except.error Trap.stackUnderflow)) := by
  rfl

/-- R76-2: the round-73 zero phantom was never benign — C plus 5
    zero bits ends with a two-element stack and reports
    `badFinalStack`, not value 8. -/
theorem run_phantom_pushNat0_badFinalStack76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => runEncoded 9 100 [] (encodeCode code ++ [false, false, false, false, false]))
      = some (Sum.inl (Except.error Trap.badFinalStack)) := by
  rfl

/-- R76-1: a 15-bit tail (`.pushInt 5` then `.add`) makes C compute
    13 instead of 8 — a phantom tail changes the value. -/
theorem run_tail_pushInt5_add_value13_76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => runEncoded 9 100 []
        (encodeCode code ++ [false, false, false, true, false, true, true, true, true, true, false,
                             false, true, false, false]))
      = some (Sum.inl (Except.ok (Value.int 13))) := by
  rfl

/-- R76-1, control: the `.add` phantom is generic — A plus the same
    4-bit tail traps as well. -/
theorem run_tail_add_A_traps76 :
    (codeOf "1+1+1+1+1+1+1").bind
      (fun code => runEncoded 9 100 [] (encodeCode code ++ [false, true, false, false]))
      = some (Sum.inl (Except.error Trap.stackUnderflow)) := by
  rfl

/-- R76-1: the position walker agrees — 16 positions, ending at 88. -/
theorem decodePositions_tail_add76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodePositions (encodeCode code ++ [false, true, false, false]))
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84, 88] := by
  decide

#print axioms run_C_value8_76
#print axioms decode_tail_add76
#print axioms decode_tail_sub76
#print axioms decode_tail_mul76
#print axioms decode_tail_lt76
#print axioms decode_tail_eqNat76
#print axioms decode_tail_select76
#print axioms decode_tail_incomplete76
#print axioms decode_tail_unassigned76
#print axioms run_tail_add_traps76
#print axioms run_phantom_pushNat0_badFinalStack76
#print axioms run_tail_pushInt5_add_value13_76
#print axioms run_tail_add_A_traps76
#print axioms decodePositions_tail_add76
