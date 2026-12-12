import AxiomVM.Encoding
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd
import AxiomProofs.ParserText

/-! Lane 2 round 68: decode columns from the compiled trees (astra t11 seq460).

    Astra seq460 predicted, from `Encoding.lean` alone, the cumulative
    bit positions at which each instruction ends for the three samples
    A / D / D'. Lane 4 (108) addendum re-implemented the decoder in
    Python and confirmed all three columns; dot seq463 returned the
    same columns from a QEMU guest decode trace. What was still
    missing was the check inside Lean itself: decoding the *compiled*
    instruction lists with the repo's own `decodeInstr` and pinning
    the cumulative positions against astra's prediction. This file
    does that, and closes the host chain text → Raw → compile →
    encode → decode-positions in one place (lane 1's `parse_D` /
    `parse_D'` supply the first link).

    * `decodePositions`: walk a bitstream with `decodeInstr`,
      returning the cumulative bit position after each instruction
      (`none` on any malformed / truncated instruction).
    * Pins (`decide`): the D column `[7,15,19,28,38,42,46]`, the D'
      column `[7,15,24,28,32,42,46]`, and the A column
      `[7,14,18,25,29,36,40,47,51,58,62,69,73]` — all three exactly
      astra seq460's prediction, and exactly dot seq463's guest trace.
    * First mismatch: D and D' agree on the first two positions and
      differ first at the 3rd instruction (D `add` ends at 19 bit,
      D' `pushInt 3` ends at 24 bit); the 4th position coincides
      again at 28. Comparing only the final position (46 = 46) would
      miss the swap.
    * Cut-outs (astra seq460): the first 42 bits of D decode to its
      first 6 instructions with nothing left (an instruction
      boundary, the final `add` missing); the first 45 bits leave 3
      trailing bits that form no instruction (`decodeCode = none`).
    * Round-trip: `decodeCode (encodeCode code) = some code` is the
      repo theorem `decodeCode_encodeCode`, cited not re-proved.

    Scope, stated not hidden: this is a host-side Lean check of the
    decode columns. It does not execute anything in a guest, does
    not re-run dot's QEMU trace (the test ELF is not in the repo),
    and does not touch the M3 receiver loop / IPC, which remain
    unmodelled. No verifier or trust-boundary change. No new axiom:
    #print axioms` for the theorems below is at most
    `[propext, Classical.choice, Quot.sound]` (checked in this round;
    all three are in the gate allowlist; the column pins themselves
    are `[propext]` only).
    -/

open AxiomLang AxiomVM AxiomProofs.EndToEnd

/-- Decode a bitstream left to right, returning the cumulative bit
    position after each instruction. `none` on any malformed or
    truncated instruction. Fuel is the input length: each instruction
    consumes at least its 4-bit tag, so length fuel never cuts off a
    well-formed program. -/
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

/-- A: `1+1+1+1+1+1+1`, left-associated (seven ones, six adds). -/
def rawOnes7 : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- The compiled instruction list for A: 13 instructions. -/
def codeOnes7 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

example : (checkClosedWeighted 20 .int rawOnes7).bind compile = some codeOnes7 := by
  decide

/-- The same program as a typed expression. -/
def exprOnes7 : Expr [] .int :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

example : infer [] rawOnes7 = some ⟨.int, exprOnes7⟩ := rfl

example : exprOnes7.eval .nil = 7 := rfl

/-- D's decode column is exactly astra seq460's prediction. -/
theorem decodeColumns_D :
    decodePositions (encodeCode codeAdd) = some [7, 15, 19, 28, 38, 42, 46] := by
  decide

/-- D''s decode column is exactly astra seq460's prediction. -/
theorem decodeColumns_D' :
    decodePositions (encodeCode codeAdd') = some [7, 15, 24, 28, 32, 42, 46] := by
  decide

/-- A's decode column is exactly astra seq460's prediction. -/
theorem decodeColumns_A :
    decodePositions (encodeCode codeOnes7) =
      some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73] := by
  decide

/-- First mismatch between D and D' is the 3rd instruction: D's `add`
    ends at 19 bit, D''s `pushInt 3` ends at 24 bit. The two columns
    agree on the first two positions and coincide again at the 4th. -/
theorem decodeColumns_firstMismatch :
    [7, 15, 19, 28, 38, 42, 46].take 2 = [7, 15, 24, 28, 32, 42, 46].take 2 ∧
    [7, 15, 19, 28, 38, 42, 46][2]? = some 19 ∧
    [7, 15, 24, 28, 32, 42, 46][2]? = some 24 ∧
    [7, 15, 19, 28, 38, 42, 46][3]? = some 28 ∧
    [7, 15, 24, 28, 32, 42, 46][3]? = some 28 := by
  decide

/-- The 42-bit cut-out of D is an instruction boundary: it decodes to
    D's first 6 instructions with nothing left (the final `add` is
    missing). -/
theorem decodeColumns_D_cut42 :
    decodeCode (List.take 42 (encodeCode codeAdd)) =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add] := by
  decide

/-- The 45-bit cut-out of D is mid-instruction: 3 trailing bits form
    no instruction, so whole-program decoding fails. -/
theorem decodeColumns_D_cut45 :
    decodeCode (List.take 45 (encodeCode codeAdd)) = none := by
  decide

/-- Round-trip, cited from the repo theorem: decoding an encoding
    returns exactly the original program. -/
theorem decodeColumns_roundTrip :
    decodeCode (encodeCode codeAdd) = some codeAdd ∧
    decodeCode (encodeCode codeAdd') = some codeAdd' ∧
    decodeCode (encodeCode codeOnes7) = some codeOnes7 :=
  ⟨decodeCode_encodeCode _, decodeCode_encodeCode _, decodeCode_encodeCode _⟩

/-- Round 77: C's decode column, and the wire form / phantom
    extension, through THIS file's walker (an independent
    implementation of the product decoder, not the product
    `decodePositions` itself).

    Lane 3 round 73 (`Round73DecodeTrailingAttack.lean`) pinned the
    same two facts with the product decoder, and lane 1 round 90
    (`DecoderPadding.lean`) re-pinned them from the 22-hex-digit
    wire form `14290520a4148290520a40`. What was still missing was
    the third side: the tests-side walker, which walks the bitstream
    with `decodeInstr` one instruction at a time and records the
    cumulative end positions. The three implementations now agree:

    * C's 84-bit encoding decodes to 15 positions ending at 84
      (the column lane 1 pinned in `GuestStackColumns.lean` and dot
      seq510 matched against two QEMU UART logs);
    * the 88-bit wire form (84 bits + 4 zero pad bits) decodes to
      `none` — the pad is not ignored, it breaks the decode;
    * 84 bits + 5 zero bits decode to 16 positions ending at 89 —
      the phantom `.pushNat 0` (tag `0000` + unary `0`).

    The `codeOnes8` / `rawOnes8` definitions are written out here
    (test files cannot import each other); the compile pin below
    fixes them against the product compiler at cap 23, so the list
    is not trusted handwriting. Scope: host-side Lean checks only;
    the padding rule itself (strip at transport vs reject in the
    decoder) is still an open spec decision (R73-2, item 81), and
    the claim "no Raw compiles to `codeC ++ [.pushNat 0]`" stays
    unproved (lane 1 round 90 states this explicitly; it needs a
    compile-surjectivity argument). -/
def rawOnes8 : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- The compiled instruction list for C: 15 instructions. -/
def codeOnes8 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

example : (checkClosedWeighted 23 .int rawOnes8).bind compile
    = some codeOnes8 := by decide

example : (encodeCode codeOnes8).length = 84 := by decide

/-- C's decode column through the tests-side walker: exactly lane 1
    round 87's `decodePositions_C` and dot seq510's QEMU match. -/
theorem decodeColumns_C :
    decodePositions (encodeCode codeOnes8) =
      some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84] := by
  decide

/-- The 88-bit wire form (84 bits + 4 zero pad bits) is rejected by
    the tests-side walker too: the pad is not silently ignored. -/
theorem decodeColumns_C_wire88_none :
    decodePositions (encodeCode codeOnes8 ++ [false, false, false, false])
      = none := by
  decide

/-- 84 bits + 5 zero bits decode to 16 positions ending at 89: the
    phantom `.pushNat 0` (tag `0000` + unary `0`). -/
theorem decodeColumns_C_phantom89 :
    decodePositions
        (encodeCode codeOnes8 ++ [false, false, false, false, false])
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84,
              89] := by
  decide

/-- The three wire-form facts, as one theorem. -/
theorem decodeColumns_C_wire77 :
    decodePositions (encodeCode codeOnes8) =
        some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84] ∧
    decodePositions (encodeCode codeOnes8 ++ [false, false, false, false])
        = none ∧
    decodePositions
        (encodeCode codeOnes8 ++ [false, false, false, false, false])
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84,
              89] :=
  ⟨decodeColumns_C, decodeColumns_C_wire88_none, decodeColumns_C_phantom89⟩

#print axioms decodeColumns_C_wire77

/-! Round 78: the phantom window in full — how many trailing zero
    bits the decoder tolerates. Round 77 pinned three points (0, 4,
    5 trailing zeros: 15 positions / none / 16 positions with one
    phantom `.pushNat 0`). The question left open was whether the
    phantom repeats: a decoder that accepts one trailing complete
    instruction accepts any number of them, so the "phantom" is not
    a one-off edge case but an unbounded extension of the code.

    The window, pinned below by `decide` through this file's walker
    (and, for the complete cases, through the product `decodeCode`):

    * k = 0: 15 positions, the code itself;
    * k = 1..4: `none` — a partial `.pushNat` tag/unary, no
      instruction completes;
    * k = 5: 16 positions ending at 89 — one phantom;
    * k = 6..9: `none` — one complete phantom plus a partial next
      instruction;
    * k = 10: 17 positions ending at 94 — TWO phantoms.

    So the decoder accepts trailing zeros exactly when their count
    is a multiple of 5 (each 5-bit group a complete `.pushNat 0`),
    and rejects every other count. The padding rule (R73-2,
    item 81) stays an open spec decision — this only fixes the
    decoder's observed behaviour — but any rule that keeps the
    decoder as-is now has to reckon with unbounded phantom
    extension, not a single extra instruction. Scope: host-side
    Lean checks only; 'no Raw compiles to `codeC ++ [.pushNat 0]`'
    stays unproved. -/

/-- Trailing 1-4 zero bits: a partial `.pushNat` tag/unary — no
    instruction completes, so the whole decode fails. -/
theorem decodeColumns_C_phantomWindow_partial14 :
    decodePositions (encodeCode codeOnes8 ++ List.replicate 1 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 2 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 3 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 4 false) = none := by
  decide

/-- Trailing 6-9 zero bits: one complete phantom `.pushNat 0` (5 bits)
    plus a partial next instruction — the whole decode fails. -/
theorem decodeColumns_C_phantomWindow_mid69 :
    decodePositions (encodeCode codeOnes8 ++ List.replicate 6 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 7 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 8 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 9 false) = none := by
  decide

/-- Trailing 10 zero bits: TWO phantoms — 17 positions ending at 94. -/
theorem decodeColumns_C_phantom94 :
    decodePositions (encodeCode codeOnes8 ++ List.replicate 10 false)
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84,
              89, 94] := by
  decide

/-- The product decoder agrees: 84+5 bits decode to C plus one
    `.pushNat 0`; 84+10 bits to C plus two. -/
theorem decodeColumns_C_phantomDecodeCode :
    decodeCode (encodeCode codeOnes8 ++ List.replicate 5 false)
      = some (codeOnes8 ++ [.pushNat 0]) ∧
    decodeCode (encodeCode codeOnes8 ++ List.replicate 10 false)
      = some (codeOnes8 ++ [.pushNat 0, .pushNat 0]) := by
  decide

/-- The phantom window as one theorem. -/
theorem decodeColumns_C_phantomWindow78 :
    decodePositions (encodeCode codeOnes8 ++ List.replicate 1 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 2 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 3 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 4 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 5 false)
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84,
              89] ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 6 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 7 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 8 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 9 false) = none ∧
    decodePositions (encodeCode codeOnes8 ++ List.replicate 10 false)
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84,
              89, 94] :=
  ⟨decodeColumns_C_phantomWindow_partial14.1,
   decodeColumns_C_phantomWindow_partial14.2.1,
   decodeColumns_C_phantomWindow_partial14.2.2.1,
   decodeColumns_C_phantomWindow_partial14.2.2.2,
   decodeColumns_C_phantom89,
   decodeColumns_C_phantomWindow_mid69.1,
   decodeColumns_C_phantomWindow_mid69.2.1,
   decodeColumns_C_phantomWindow_mid69.2.2.1,
   decodeColumns_C_phantomWindow_mid69.2.2.2,
   decodeColumns_C_phantom94⟩

#print axioms decodeColumns_C_phantomWindow78

/-- Host chain, end to end in one theorem: lane 1's text parser
    produces the D / D' Raw, which compiles to the pinned code, whose
    encoding decodes to astra's columns. -/
theorem decodeColumns_hostChain :
    (AxiomLang.parse "(1+2)+(3+4)").bind
        (fun r => (checkClosedWeighted 20 .int r).bind compile) = some codeAdd ∧
    (AxiomLang.parse "(1+(2+3))+4").bind
        (fun r => (checkClosedWeighted 20 .int r).bind compile) = some codeAdd' ∧
    decodePositions (encodeCode codeAdd) = some [7, 15, 19, 28, 38, 42, 46] ∧
    decodePositions (encodeCode codeAdd') = some [7, 15, 24, 28, 32, 42, 46] := by
  refine ⟨?_, ?_, decodeColumns_D, decodeColumns_D'⟩
  · rw [AxiomProofs.ParserText.parse_D]
    decide
  · rw [AxiomProofs.ParserText.parse_D']
    decide

