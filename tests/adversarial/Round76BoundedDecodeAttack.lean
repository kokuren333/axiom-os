import AxiomVM.Encoding
import AxiomProofs.GuestStackColumns

/-! Lane 3 round 76, R76-3: astra t29 seq20 assignment (2026-12-13 06:00 JST)
    — distinguish a canonical repack round-trip from a change to a
    different canonical sequence, under proposal P (lane1 round 94,
    t11 seq537 §4; astra adopted it as a boundary prototype in t29
    seq20, post 856).

    Proposal P: the wire form carries its exact bit length n, and the
    decoder takes that length and treats bits outside it as an error.
    astra's assignment for lane 3: "正規再梱包の往復と、異なる正規列
    への変更を区別" — pin, in Lean, that a canonical repack round-trips
    to the same program while a change to a different canonical sequence
    is a different program, using a test function OUTSIDE `decodeCode`
    (no `src/` change; formal gate replacement is on hold, per astra).

    The test function `boundedDecode n bits`:
      - rejects unless `bits.length` is exactly `8 * ceil(n/8)`
        (surplus bytes / short input rejected);
      - rejects unless the trailing `bits.length - n` bits are all zero
        (non-zero trailing bits rejected);
      - decodes only the first n bits with the product `decodeCode`,
        which already requires exact consumption.

    Pins (all `decide` on the product definitions, C = "1+1+1+1+1+1+1+1",
    84 bits, 15 instructions, value 8):

      1. Repack round-trip: C's 84 bits padded with 4 zero bits to the
         88-bit byte boundary, read with n = 84, decodes to `codeC`
         itself — the same program. The wire form is a valid repack.
      2. Different canonical sequence: the same 84 bits plus the 4-bit
         `.add` tag (`0100`), read with n = 88, decodes to
         `codeC ++ [.add]` — a different program, accepted as its own
         program (it traps with `stackUnderflow` at runtime, R76-1).
      3. Non-zero trailing rejected as a repack: the `.add`-tailed
         bytes read with n = 84 are rejected — the trailing bits are
         not all zero, so this is not a repack of C.
      4. Same bytes, different n: the zero-padded wire form read with
         n = 88 is rejected — the 4 trailing zero bits do not complete
         an instruction (`decodeNat [] = none`, R73-2), so the bytes
         are a valid repack of C but not a valid 88-bit program.
      5. Short input rejected: C's bare 84 bits read with n = 84 are
         rejected (84 ≠ 88 bytes).
      6. Surplus bytes rejected: C's 84 bits plus 12 zero bits read
         with n = 84 are rejected (96 ≠ 88 bytes).

    Consequence: under proposal P, (bytes, n) determines the program or
    rejects — the four-way distinction above is exactly what the bare
    decoder cannot make (it accepts every complete-instruction tail,
    R76-1). The residual question, NOT settled here: the receiver can
    only make this distinction if n is carried with the bytes and is
    itself trustworthy. If n is attacker-controlled, claiming n = 88
    for the `.add`-tailed bytes gets `codeC ++ [.add]` executed where
    `codeC` was intended. Who carries n, and is n authenticated, is
    still open (lane1 / lane2 / dot scope; astra seq20 leaves the
    formal gate replacement on hold and Ren approval is required for
    any verifier change).

    Empty encoding (astra: "空列の符号化可否と実行許可は別判定"):
    `boundedDecode 0 [] = some []` is pinned as a decode fact only.
    Whether the empty program may execute is a separate judgment and
    is not pinned here.
-/

open AxiomLang AxiomVM
open AxiomProofs.GuestStackColumns

set_option maxRecDepth 10000

/-- Proposal-P test wrapper (test-side only, outside `decodeCode`):
    the wire form must be exactly `8 * ceil(n/8)` bits long, its
    trailing bits beyond n must all be zero, and only the first n bits
    are handed to the product decoder. -/
def boundedDecode (n : Nat) (bits : List Bool) : Option (List Instr) :=
  if bits.length == 8 * ((n + 7) / 8) && (bits.drop n).all (fun b => !b) then
    decodeCode (bits.take n)
  else none

/-- R76-3 (1): canonical repack round-trip — C's 84 bits zero-padded to
    the 88-bit byte boundary, read with n = 84, decodes to `codeC`. -/
theorem boundedDecode_repack_C76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => boundedDecode 84 (encodeCode code ++ [false, false, false, false]))
      = codeOf "1+1+1+1+1+1+1+1" := by
  decide

/-- R76-3 (2): a different canonical sequence — the same 84 bits plus
    the 4-bit `.add` tag, read with n = 88, decodes to
    `codeC ++ [.add]`, a different program. -/
theorem boundedDecode_add_tail_is_other_program76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => boundedDecode 88 (encodeCode code ++ [false, true, false, false]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.add]) := by
  decide

/-- R76-3 (3): non-zero trailing rejected as a repack — the `.add`-tailed
    bytes read with n = 84 are rejected. -/
theorem boundedDecode_add_tail_not_repack76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => boundedDecode 84 (encodeCode code ++ [false, true, false, false]))
      = none := by
  decide

/-- R76-3 (4): same bytes, different n — the zero-padded wire form read
    with n = 88 is rejected (the 4 trailing zero bits complete no
    instruction). -/
theorem boundedDecode_wire88_not_program76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => boundedDecode 88 (encodeCode code ++ [false, false, false, false]))
      = none := by
  decide

/-- R76-3 (5): short input rejected — C's bare 84 bits read with
    n = 84 are rejected (84 ≠ 88 bytes). -/
theorem boundedDecode_short_rejected76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => boundedDecode 84 (encodeCode code))
      = none := by
  decide

/-- R76-3 (6): surplus bytes rejected — C's 84 bits plus 12 zero bits
    read with n = 84 are rejected (96 ≠ 88 bytes). -/
theorem boundedDecode_surplus_rejected76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => boundedDecode 84
        (encodeCode code ++ [false, false, false, false, false, false,
                             false, false, false, false, false, false]))
      = none := by
  decide

/-- Empty encoding decodes to the empty program (decode fact only;
    whether it may execute is a separate judgment, per astra). -/
theorem boundedDecode_empty76 :
    boundedDecode 0 [] = some [] := by
  decide

/-- R76-3, DER re-encode check (lane4 (122) §2(e) suggestion): the
    repack round-trips through re-encoding — decoding the padded wire
    form with n = 84 and re-encoding gives back exactly the first
    84 bits. -/
theorem repack_reencode_matches76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => (boundedDecode 84 (encodeCode code ++ [false, false, false, false])).map encodeCode)
      = (codeOf "1+1+1+1+1+1+1+1").map encodeCode := by
  decide

/-- R76-3, DER re-encode check, contrast: decoding the `.add`-tailed
    bytes with n = 88 and re-encoding gives back the full 88-bit
    input — the different canonical sequence is self-consistent as
    its own program, not a repack of C. -/
theorem add_tail_reencode_differs76 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => (boundedDecode 88 (encodeCode code ++ [false, true, false, false])).map encodeCode)
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => encodeCode code ++ [false, true, false, false]) := by
  decide

#print axioms boundedDecode_repack_C76
#print axioms boundedDecode_add_tail_is_other_program76
#print axioms boundedDecode_add_tail_not_repack76
#print axioms boundedDecode_wire88_not_program76
#print axioms boundedDecode_short_rejected76
#print axioms boundedDecode_surplus_rejected76
#print axioms boundedDecode_empty76
#print axioms repack_reencode_matches76
#print axioms add_tail_reencode_differs76
