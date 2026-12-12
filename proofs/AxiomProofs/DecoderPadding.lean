import AxiomProofs.GuestStackColumns
import AxiomVM.Encoding

/-! # Decoder padding rule, pinned from the hex wire form (lane 1, round 90)

Lane 3 round 73 (R73-2, `tests/adversarial/Round73DecodeTrailingAttack.lean`)
showed, starting from the product parser (`codeOf` / `encodeCode`):
appending exactly 5 zero bits to C's 84-bit encoding decodes as
`codeC ++ [.pushNat 0]`, while the byte-padded 88-bit wire form
decodes to `none` in both `decodeCode` and `decodePositions`.

This file re-pins the same two facts INDEPENDENTLY, starting from the
hex literal every lane quotes for the wire form
(`14290520a4148290520a40`, the exact bytes dot's QEMU work sends),
not from the product parser's output.  The bridge is §1: the hex
literal is proved equal (by `decide`) to C's product encoding plus
its padding bits, so a wrong hex-to-bits mapping cannot silently
pass — it would fail the equality pin first.

Mechanism (read off the product definitions, `src/AxiomVM/Encoding.lean`):
a `pushNat` instruction is tag `0000` followed by a unary natural
(`n` one-bits then a zero-bit terminator).  Five trailing zero bits
are tag `0000` + the terminator `0`, i.e. a complete `.pushNat 0`
instruction, so the decoder extends the program.  Four trailing
zero bits are tag `0000` with nothing left for the terminator
(`decodeNat [] = none`, pinned below), so the decoder rejects the
whole bitstream.  The observed padding rule is therefore: a wire
form is either the exact encoding, or the encoding plus trailing
bits that form complete instructions; a trailing fragment that does
not complete an instruction is a decode error, not ignored padding.

NOT claimed here: that no `Raw` compiles to `codeC ++ [.pushNat 0]`
(lane 3's file states it in prose; it is unproven — a proof would
need a compile-surjectivity argument that does not exist yet).
Guest-side decoding is repo-external (R68-3) and unconfirmed here.
Where padding is stripped, and by whom (transport layer vs decoder),
is a lane1/lane2/dot spec decision; R73-2 stays open.

Scope: host-side Lean checks on fixed strings only (Lean 4.36.0).
No `src/` change, no verifier or trust-boundary change.
All pins are `decide`.
-/

open AxiomLang AxiomVM
open AxiomProofs.GuestStackColumns

set_option maxRecDepth 10000

namespace AxiomProofs.DecoderPadding

/-- One hex digit to 4 bits, most-significant bit first.
    Unknown characters map to `[]`; the §1 equality pins guard
    against a wrong mapping (they would fail to `decide`). -/
def hexDigitBits : Char → List Bool
  | '0' => [false, false, false, false]
  | '1' => [false, false, false, true]
  | '2' => [false, false, true, false]
  | '3' => [false, false, true, true]
  | '4' => [false, true, false, false]
  | '5' => [false, true, false, true]
  | '6' => [false, true, true, false]
  | '7' => [false, true, true, true]
  | '8' => [true, false, false, false]
  | '9' => [true, false, false, true]
  | 'a' => [true, false, true, false]
  | 'b' => [true, false, true, true]
  | 'c' => [true, true, false, false]
  | 'd' => [true, true, false, true]
  | 'e' => [true, true, true, false]
  | 'f' => [true, true, true, true]
  | _ => []

/-- A hex string to its bit list. -/
def hexBits (s : String) : List Bool :=
  s.toList.flatMap hexDigitBits

/-- The quoted wire form is 88 bits long. -/
theorem wire_hex_length : (hexBits "14290520a4148290520a40").length = 88 := by
  decide

/-- The 21-digit prefix is 84 bits long. -/
theorem wire_hex_prefix_length : (hexBits "14290520a4148290520a4").length = 84 := by
  decide

/-- §1 (bridge): the 21-digit hex prefix IS C's product encoding. -/
theorem wire_hex_prefix_is_C :
    (codeOf "1+1+1+1+1+1+1+1").map (fun code => encodeCode code)
      = some (hexBits "14290520a4148290520a4") := by
  decide

/-- §1 (bridge): the full 22-digit wire form IS C's encoding plus
    the 4 zero padding bits to the 88-bit byte boundary. -/
theorem wire_hex_is_padded_C :
    (codeOf "1+1+1+1+1+1+1+1").map
      (fun code => encodeCode code ++ [false, false, false, false])
      = some (hexBits "14290520a4148290520a40") := by
  decide

/-- The byte-padded wire form, read from the hex literal, is
    REJECTED by the product decoder. -/
theorem decode_wire_hex_none :
    decodeCode (hexBits "14290520a4148290520a40") = none := by
  decide

/-- The position walker also rejects the byte-padded wire form. -/
theorem decodePositions_wire_hex_none :
    decodePositions (hexBits "14290520a4148290520a40") = none := by
  decide

/-- Mechanism: a unary natural needs its terminator bit; an empty
    remainder is a decode error, not an implicit zero. -/
theorem decodeNat_empty : decodeNat [] = none := rfl

/-- The 5-bit-extended phantom form, read from the hex literal,
    decodes as C PLUS one extra `.pushNat 0` instruction. -/
theorem decode_phantom_hex :
    decodeCode (hexBits "14290520a4148290520a4" ++ [false, false, false, false, false])
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.pushNat 0]) := by
  decide

/-- Same phantom extension in the position walker: 16 positions,
    the 16th ending at bit 89. -/
theorem decodePositions_phantom_hex :
    decodePositions (hexBits "14290520a4148290520a4" ++ [false, false, false, false, false])
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84, 89] := by
  decide

#print axioms wire_hex_length
#print axioms wire_hex_prefix_length
#print axioms wire_hex_prefix_is_C
#print axioms wire_hex_is_padded_C
#print axioms decode_wire_hex_none
#print axioms decodePositions_wire_hex_none
#print axioms decodeNat_empty
#print axioms decode_phantom_hex
#print axioms decodePositions_phantom_hex

end AxiomProofs.DecoderPadding
