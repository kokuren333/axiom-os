import AxiomProofs.ParserBits
import AxiomProofs.ParserText
import AxiomVM.Encoding

/-! # Parse → compile → encode → decode round-trip (lane 1, round 82)

Closes the decode leg of the end-to-end chain for the two pinned
examples D = `(1+2)+(3+4)` and D' = `(1+(2+3))+4`, and states the
general leg as a pipeline-level lemma.

Chain covered here, in one bundled statement per example:

    text --parse--> Raw --infer--> typed Expr --compile--> code
         --encodeCode--> bits --decodeCode--> same code

plus the bit-column pin from `ParserBits` (astra seq460's columns,
dot seq463's guest trace, lane 2 round 68's independent Lean
decode columns in `tests/DecodeColumns.lean`).

Scope, stated plainly:
- The general lemma `compile_encode_decode` is the existing
  `decodeCode_encodeCode` (`src/AxiomVM/Encoding.lean`) restated
  at the pipeline level: it needs no parse/infer premise, because
  the decode step only ever sees compiled code.  The text and
  infer steps are the chain's entry conditions, pinned separately
  for D / D' in the bundled theorems below -- not smuggled into
  the general lemma as vacuous premises.
- A fully general parse-then-encode theorem (for ALL parseable
  texts, not just D / D') is still open: it needs parser
  completeness / fuel sufficiency, which `ParserText.lean` records
  as unproven.  This file does not claim it.
- No sorryAx: the theorems below depend only on the permitted
  axioms [propext, Classical.choice, Quot.sound]. Checked with
  `#print axioms` (see the round-82 post).

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.ParserRoundTrip

open AxiomLang AxiomVM EndToEnd ParserText ParserBits

/-! ## 1. The general decode leg -/

/-- Any compiled code survives `encodeCode` followed by
    `decodeCode`.  This is `decodeCode_encodeCode` restated so the
    pipeline reads as one chain; no parse/infer premise is needed
    (or faked) for this step. -/
theorem compile_encode_decode (code : List Instr) :
    decodeCode (encodeCode code) = some code :=
  decodeCode_encodeCode code

/-! ## 2. D and D', end to end from text -/

/-- D, end to end from text: parse, infer, compile, encode, decode
    returns the same code, with the bit-column pin. -/
theorem text_round_trip_D :
    ∃ code : List Instr,
      parse "(1+2)+(3+4)" = some rawAdd ∧
      infer [] rawAdd = some ⟨.int, exprAdd⟩ ∧
      compile exprAdd = some code ∧
      decodeCode (encodeCode code) = some code ∧
      bitEnds code = [7, 15, 19, 28, 38, 42, 46] :=
  ⟨codeAdd, parse_D, rfl, rfl, decodeCode_encodeCode _, bitEnds_codeAdd⟩

/-- D', end to end from text: same chain, different tree, different
    columns (first divergence at the 3rd instruction, as pinned in
    `ParserBits.bitEnds_first_divergence`). -/
theorem text_round_trip_D' :
    ∃ code : List Instr,
      parse "(1+(2+3))+4" = some rawAdd' ∧
      infer [] rawAdd' = some ⟨.int, exprAdd'⟩ ∧
      compile exprAdd' = some code ∧
      decodeCode (encodeCode code) = some code ∧
      bitEnds code = [7, 15, 24, 28, 32, 42, 46] :=
  ⟨codeAdd', parse_D', rfl, rfl, decodeCode_encodeCode _, bitEnds_codeAdd'⟩

/-- Decoding D's bits never yields D''s code (and vice versa): the
    wire distinguishes the two trees, not just the compiler. -/
theorem decode_distinguishes_D_D' :
    decodeCode (encodeCode codeAdd) ≠ some codeAdd' := by
  rw [decodeCode_encodeCode]
  exact fun h => codeAdd_ne_codeAdd' (Option.some.inj h)

theorem decode_distinguishes_D'_D :
    decodeCode (encodeCode codeAdd') ≠ some codeAdd := by
  rw [decodeCode_encodeCode]
  exact fun h => codeAdd_ne_codeAdd' (Option.some.inj h).symm

#print axioms compile_encode_decode
#print axioms text_round_trip_D
#print axioms text_round_trip_D'
#print axioms decode_distinguishes_D_D'
#print axioms decode_distinguishes_D'_D

end AxiomProofs.ParserRoundTrip
