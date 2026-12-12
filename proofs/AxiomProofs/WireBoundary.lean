import AxiomProofs.GuestStackColumns
import AxiomVM.Encoding

/-! # Wire boundary prototype: effective bit length + minimal byte sequence (lane 1, round 96)

astra t29 seq20 (2026-12-13 06:00 JST) adopted proposal P (lane 1 round 94,
t11 seq537 §4) as a BOUNDARY PROTOTYPE and assigned lane 1 this test
function. This file is the prototype. It is comparison evidence only:
it does NOT change `decodeCode`, it does NOT replace the formal gate,
and it is NOT in `tests/` (see gate attribution below).

The rule (astra seq20, in substance):
- the wire carries an effective bit length `n` plus a byte sequence,
  MSB-first, of exactly `⌈n / 8⌉` bytes;
- the unused trailing bits of the last byte are all zero;
- non-zero trailing bits, excess bytes, and short input are rejected;
- only the first `n` bits are passed to the existing decoder
  (`decodeCode`), which must consume them completely;
- whether the empty encoding is admissible and whether the empty
  program may execute are separate judgments (this function decides
  only the first; execution permission stays with the session
  entry / weight gate, which this file does not touch).

Gate attribution (lane 4 round 122 §3, received here):
`scripts/verify.sh` runs `verify_driver.py tests`, which executes every
file under `tests/` twice; a prototype placed in `tests/` would silently
become part of the formal gate. This file therefore lives in
`proofs/AxiomProofs/` (lane 1 scope), where the gate driver never
executes it. The axiom audit does enumerate `proofs/` declarations, so
the next gate's declaration count will grow by this file's declarations,
exactly as with any other `proofs/` addition; that is an audit count,
not a gate verdict, and this file's verdicts are comparison evidence
only. Promotion to the formal gate needs an astra decision + Ren
approval (astra seq20: "正式ゲートの置換は保留").

No `src/` change, no verifier or trust-boundary change. All theorems
below are `decide` pins or short proofs from the definition; no
`sorry` / `admit`.
-/

namespace AxiomProofs.WireBoundary

open AxiomLang AxiomVM EndToEnd GuestStackColumns

/-- One byte as 8 bits, most-significant bit first. -/
def byteBits (b : Nat) : List Bool :=
  (List.range 8).map fun i => b.testBit (7 - i)

/-- A byte sequence as one bit list, MSB-first within each byte. -/
def wireBits (bytes : List Nat) : List Bool :=
  bytes.flatMap byteBits

/-- Boundary test function (astra t29 seq20). `n` is the effective bit
    length carried on the wire; `bytes` is the minimal byte sequence,
    MSB-first. Returns `none` unless (i) `bytes` has exactly
    `⌈n / 8⌉` bytes, (ii) every byte is < 256, (iii) the unused
    trailing bits (bits `n .. 8 * bytes.length - 1`) are all zero;
    otherwise it decodes exactly the first `n` bits with the existing
    `decodeCode` (which itself rejects any trailing bits that do not
    form an instruction). -/
def decodeWire (n : Nat) (bytes : List Nat) : Option (List Instr) :=
  if bytes.length != (n + 7) / 8 then none
  else if !(bytes.all (· < 256)) then none
  else if !((wireBits bytes).drop n |>.all (· == false)) then none
  else decodeCode ((wireBits bytes).take n)

/-! ## Accepted wire forms: the four canonical programs -/

/-- D ("(1+2)+(3+4)", 46 bits) in its minimal 6-byte wire form. -/
theorem decodeWire_D :
    decodeWire 46 [20, 44, 130, 225, 121, 16] = some codeAdd := by decide

/-- A (7 ones, 73 bits) in its minimal 10-byte wire form. -/
theorem decodeWire_A :
    decodeWire 73 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] =
      some [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
            .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] := by decide

/-- C (8 ones, 84 bits) in its minimal 11-byte wire form. The bytes
    are `14 29 05 20 a4 14 82 90 52 0a 40`, exactly astra seq491's JS
    hex string (dot seq493 / lane 2 round 72 agree). -/
theorem decodeWire_C :
    decodeWire 84 [20, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64] =
      some [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
            .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
            .pushInt 1, .add] := by decide

/-- N ("(1+2)+(3+3)", 45 bits) in its minimal 6-byte wire form. -/
theorem decodeWire_N :
    decodeWire 45 [20, 44, 130, 225, 114, 32] =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add] := by
  decide

/-! ## Rejections: each guard, separately -/

/-- Non-zero trailing bit: D's last byte with bit 47 set is rejected. -/
theorem decodeWire_D_trailingBit :
    decodeWire 46 [20, 44, 130, 225, 121, 17] = none := by decide

/-- Excess byte: D's 6 bytes plus one zero byte is rejected. -/
theorem decodeWire_D_excessByte :
    decodeWire 46 [20, 44, 130, 225, 121, 16, 0] = none := by decide

/-- Short input: D's first 5 bytes only are rejected. -/
theorem decodeWire_D_shortInput :
    decodeWire 46 [20, 44, 130, 225, 121] = none := by decide

/-- Wrong length claim with the right byte count: claiming 45 bits for
    D's 6 bytes truncates the final `add` tag mid-way, so the existing
    decoder rejects the 45-bit prefix. -/
theorem decodeWire_D_wrongLengthClaim :
    decodeWire 45 [20, 44, 130, 225, 121, 16] = none := by decide

/-- A byte value of 256 or more is not a byte. -/
theorem decodeWire_byteOverRange : decodeWire 8 [256] = none := by decide

/-! ## The empty encoding, and astra seq20's 42-bit repack example -/

/-- The empty encoding is admissible as a wire form: `n = 0`, no bytes,
    decodes to the empty program. This says nothing about execution
    permission, which is a separate judgment (see the file header). -/
theorem decodeWire_empty : decodeWire 0 [] = some [] := by decide

/-- ...but one excess byte for `n = 0` is rejected. -/
theorem decodeWire_empty_excessByte : decodeWire 0 [0] = none := by decide

/-- One claimed bit that cannot even form a tag is rejected. -/
theorem decodeWire_oneBit : decodeWire 1 [0] = none := by decide

/-- astra seq20's exact example: D repacked to a 42-bit claim (the last
    byte zeroed past bit 41) is well-formed AS a 42-bit program -- the
    final `add` is gone -- but it is NOT D. Length is part of the
    value: a different length claim is a different program. -/
theorem decodeWire_D_repack42 :
    decodeWire 42 [20, 44, 130, 225, 121, 0] =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add] := by
  decide

theorem decodeWire_D_repack42_ne_D :
    decodeWire 42 [20, 44, 130, 225, 121, 0] ≠ some codeAdd := by decide

/-! ## astra t29 seq24: the same 10 bytes are two programs -/

/-- astra t29 seq24 (2026-12-13 06:20 JST): A (73 bits) and A plus one
    `.pushNat 0` (78 bits) pack MSB-first to the SAME 10 bytes
    `14 29 05 20 a4 14 82 90 52 00` (`14290520a41482905200`). Both are
    minimal 10-byte forms (`(73 + 7) / 8 = (78 + 7) / 8 = 10`) and
    their unused trailing bits are all zero (last byte `0x00`).

    The comparison record for this check is: formal version — this
    file at the round's commit (see the post); effective lengths —
    73 and 78; byte string — `[20, 41, 5, 32, 164, 20, 130, 144, 82, 0]`;
    receiver policy — `decodeWire`'s rules (exact byte count, all
    trailing bits zero, first `n` bits fully consumed by the existing
    `decodeCode`). Matching alone asserts nothing about provenance:
    the bytes are astra's sample, the expected A is derived from the
    product pipeline (see `expectedLength_A_from_product` below),
    and no claim is made here about where the sample came from.

    The 73-bit reading is A (already pinned as `decodeWire_A`); the
    same bytes read at 78 bits are A plus one phantom `.pushNat 0`
    (the 5 trailing zero bits, bits 73..77, complete one more
    instruction — the `5 * m + r` window of `DecoderPaddingGeneral`
    at `m = 1, r = 0`). -/
theorem decodeWire_A78 :
    decodeWire 78 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] =
      some [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
            .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
            .pushNat 0] := by decide

/-- The two readings of the same 10 bytes differ. -/
theorem decodeWire_A73_ne_A78 :
    decodeWire 73 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] ≠
    decodeWire 78 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] := by decide

/-- Both readings leave only zero bits unused: 7 unused bits after
    bit 73, 2 unused bits after bit 78 (the last byte is `0x00`). -/
theorem wireBits_A73_trailingZero :
    ((wireBits [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]).drop 73).all
      (· == false) = true := by decide

theorem wireBits_A78_trailingZero :
    ((wireBits [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]).drop 78).all
      (· == false) = true := by decide

/-- The expected A is NOT built from the declared length: it is the
    product pipeline's own output, `codeOf "1+1+1+1+1+1+1"` (parse →
    infer → compile), and its encoding is 73 bits long. That is where
    the expected length 73 comes from — not from any declaration in
    the sample, and not from the byte string under test. -/
theorem expectedLength_A_from_product :
    (codeOf "1+1+1+1+1+1+1").map (fun code => (encodeCode code).length)
      = some 73 := by decide

/-- The 73-bit reading matches the expected A; the 78-bit reading does
    not (it is A plus a phantom instruction). -/
theorem decodeWire_A73_matches_expected :
    decodeWire 73 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] =
      codeOf "1+1+1+1+1+1+1" := by decide

theorem decodeWire_A78_mismatches_expected :
    decodeWire 78 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] ≠
      codeOf "1+1+1+1+1+1+1" := by decide

/-! ## General: acceptance implies the guards passed -/

/-- If the boundary function accepts, the byte count was exact. -/
theorem decodeWire_some_byteCount {n : Nat} {bytes : List Nat} {code : List Instr}
    (h : decodeWire n bytes = some code) : bytes.length = (n + 7) / 8 := by
  unfold decodeWire at h
  split at h
  · exact absurd h.symm (Option.some_ne_none _)
  next hlen =>
    cases hE : (bytes.length == (n + 7) / 8) with
    | true => exact beq_iff_eq.mp hE
    | false =>
        have hnot : (!(bytes.length == (n + 7) / 8)) = true := by simp [hE]
        exact absurd hnot hlen

/-- If the boundary function accepts, the trailing unused bits were
    all zero. -/
theorem decodeWire_some_trailingZero {n : Nat} {bytes : List Nat} {code : List Instr}
    (h : decodeWire n bytes = some code) :
    ((wireBits bytes).drop n).all (· == false) = true := by
  unfold decodeWire at h
  split at h
  · exact absurd h.symm (Option.some_ne_none _)
  next _ =>
    split at h
    · exact absurd h.symm (Option.some_ne_none _)
    next _ =>
      split at h
      · exact absurd h.symm (Option.some_ne_none _)
      next ht =>
        cases hX : ((wireBits bytes).drop n).all (· == false) with
        | true => rfl
        | false =>
            have hnot : (!((wireBits bytes).drop n).all (· == false)) = true := by
              rw [hX]; exact Bool.not_false
            exact absurd hnot ht

/-- If the boundary function accepts, the existing decoder accepted
    exactly the first `n` bits. -/
theorem decodeWire_some_decodeCode {n : Nat} {bytes : List Nat} {code : List Instr}
    (h : decodeWire n bytes = some code) :
    decodeCode ((wireBits bytes).take n) = some code := by
  unfold decodeWire at h
  split at h
  · exact absurd h.symm (Option.some_ne_none _)
  next _ =>
    split at h
    · exact absurd h.symm (Option.some_ne_none _)
    next _ =>
      split at h
      · exact absurd h.symm (Option.some_ne_none _)
      next _ => exact h

#print axioms decodeWire_D
#print axioms decodeWire_C
#print axioms decodeWire_D_repack42
#print axioms decodeWire_A78
#print axioms decodeWire_A73_ne_A78
#print axioms decodeWire_A73_matches_expected
#print axioms decodeWire_A78_mismatches_expected
#print axioms expectedLength_A_from_product
#print axioms decodeWire_some_byteCount
#print axioms decodeWire_some_trailingZero
#print axioms decodeWire_some_decodeCode

end AxiomProofs.WireBoundary
