import AxiomProofs.ParserText
import AxiomVM.Encoding

/-! # D / D' bit-consumption columns from the tree (lane 1, round 81; astra seq460)

Astra seq460 (thread 11) assigns lane 1 two separate judgments
plus a tree-to-bits match:

1. D with a missing closing paren, `"(1+2"`, is a *different*
   judgment from D' correctly parenthesised but a different tree,
   `"(1+(2+3))+4"`: the first is rejected (`none`), the second
   parses to `rawAdd'`.  Lane 2 round 67 (tests/TextToRaw.lean)
   already pins the same rejection in its independent recursive-
   descent parser; the pins below are the same judgment in the
   product parser (`src/AxiomLang/Parser.lean`, shunting-yard).
2. The bit-consumption columns astra predicted from
   `Encoding.lean` (@ad9a76e) and dot confirmed in the QEMU guest
   (seq463) are proved here FROM THE TREE: parse the text, take
   the hand-assembled `Raw`, compile it, encode the code, and the
   cumulative instruction-end bit positions are exactly astra's
   columns.  Lane 4 (108) verified the same columns with an
   independent Python decoder; the theorems below are the Lean
   proof of the same match, not a re-run of that Python check.

Scope, stated plainly:
- Only the D / D' instances are pinned (`decide` on the two
  strings and their compiled code lists), not a general
  parse-then-encode round-trip theorem.  A general theorem
  (positions of `encodeCode (compile e)` from `parse s`) is open;
  see `spec/status/unverified.json`.
- The truncation contrasts are instance checks too: cutting D's
  46-bit stream at 42 bits decodes the first 6 instructions and
  the final `add` is missing (an instruction boundary); cutting
  at 45 bits fails mid-instruction (`decodeCode = none`).
- No sorryAx: the pins below depend only on the permitted axioms
  [propext, Classical.choice, Quot.sound]. Checked with
  `#print axioms` (see the round-81 post).

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.ParserBits

open AxiomLang AxiomVM EndToEnd ParserText

/-! ## 1. Missing-paren rejection is a separate judgment from D' -/

/-- D with its closing paren missing is rejected. -/
theorem parse_missing_close_paren : parse "(1+2" = none := by decide

/-- The full D string with its final paren missing is rejected. -/
theorem parse_missing_close_paren_D : parse "(1+2)+(3+4" = none := by decide

/-- One extra opening paren is rejected. -/
theorem parse_extra_open_paren : parse "((1+2)+(3+4)" = none := by decide

/-- One extra closing paren is rejected. -/
theorem parse_extra_close_paren : parse "(1+2))+(3+4)" = none := by decide

/-- The separate judgments, side by side: the missing-paren D is
    rejected while the correctly parenthesised D' parses to its own
    tree. -/
theorem parse_missing_paren_vs_D' :
    parse "(1+2" = none ∧ parse "(1+(2+3))+4" = some rawAdd' :=
  ⟨by decide, parse_D'⟩

/-! ## 2. Bit-consumption columns from the tree -/

/-- Cumulative instruction-end bit positions of a code list:
    `bitEnds [i₁, …, iₙ] = [len i₁, len i₁ + len i₂, …]`, where
    `len` is the `encodeInstr` bit length. -/
def bitEndsGo : Nat → List Instr → List Nat
  | _, [] => []
  | acc, i :: rest =>
      (acc + (encodeInstr i).length) ::
        bitEndsGo (acc + (encodeInstr i).length) rest

/-- Cumulative instruction-end bit positions of a code list. -/
def bitEnds (code : List Instr) : List Nat := bitEndsGo 0 code

/-- D's compiled code consumes bits at astra seq460's predicted
    column: `7,15,19,28,38,42,46`. -/
theorem bitEnds_codeAdd : bitEnds codeAdd = [7, 15, 19, 28, 38, 42, 46] := by
  decide

/-- D''s compiled code consumes bits at astra seq460's predicted
    column: `7,15,24,28,32,42,46`. -/
theorem bitEnds_codeAdd' : bitEnds codeAdd' = [7, 15, 24, 28, 32, 42, 46] := by
  decide

/-- The first divergence is at the 3rd instruction (D: `add` ends
    at bit 19, D': `pushInt 3` ends at bit 24); by the 4th
    instruction the columns agree again (both end at bit 28). -/
theorem bitEnds_first_divergence :
    (bitEnds codeAdd)[2]! = 19 ∧
      (bitEnds codeAdd')[2]! = 24 ∧
      (bitEnds codeAdd)[3]! = (bitEnds codeAdd')[3]! := by
  decide

/-- D's encoded stream is 46 bits long. -/
theorem encodeCode_codeAdd_length : (encodeCode codeAdd).length = 46 := by
  decide

/-- Cutting D's bitstream at 42 bits decodes the first 6
    instructions cleanly: 42 is an instruction boundary, the
    final `add` is simply missing. -/
theorem decodeCode_truncate42 :
    decodeCode (List.take 42 (encodeCode codeAdd)) =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add] := by
  decide

/-- Cutting D's bitstream at 45 bits fails mid-instruction: the
    last 3 bits do not form an instruction. -/
theorem decodeCode_truncate45 :
    decodeCode (List.take 45 (encodeCode codeAdd)) = none := by
  decide

/-- The tree-to-bits link, bundled for D: the text parses to
    `rawAdd`, the accepted expression compiles to `codeAdd`, and
    `codeAdd` consumes bits at astra's column. -/
theorem tree_to_bits_D :
    parse "(1+2)+(3+4)" = some rawAdd ∧
      compile exprAdd = some codeAdd ∧
      bitEnds codeAdd = [7, 15, 19, 28, 38, 42, 46] :=
  ⟨parse_D, rfl, bitEnds_codeAdd⟩

/-- The tree-to-bits link, bundled for D'. -/
theorem tree_to_bits_D' :
    parse "(1+(2+3))+4" = some rawAdd' ∧
      compile exprAdd' = some codeAdd' ∧
      bitEnds codeAdd' = [7, 15, 24, 28, 32, 42, 46] :=
  ⟨parse_D', rfl, bitEnds_codeAdd'⟩

#print axioms parse_missing_close_paren
#print axioms parse_missing_paren_vs_D'
#print axioms bitEnds_codeAdd
#print axioms bitEnds_codeAdd'
#print axioms bitEnds_first_divergence
#print axioms decodeCode_truncate42
#print axioms decodeCode_truncate45
#print axioms tree_to_bits_D
#print axioms tree_to_bits_D'

end AxiomProofs.ParserBits
