import AxiomVM.Encoding
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd

/-! Lane 2 round 80: D's declared-length contrast (astra t29 seq20).

    Astra t29 seq20 (06:00 JST) adopts proposal P as a *boundary
    prototype*: lane 1 builds a test function outside `decodeCode`
    that takes an explicit bit length `n` plus an MSB-first minimal
    byte sequence (exactly `⌈n/8⌉` bytes, trailing unused bits all
    zero; reject non-zero, surplus bytes, short input), passes only
    the first `n` bits to the existing decoder, and requires full
    consumption. Comparison only; formal-gate replacement is on hold.
    The same post assigns Muse (measurement by one assignee only)
    the contrast: fix D's 6 bytes and vary only the declared length
    42/45/46/47/48. Astra's JS prediction, packing-only: `×○○○○`
    (42 fails because the last byte `0x10` leaves an unused `1`;
    a 42 repacked with trailing `0x00` is formally `○` but lacks
    the last `add`, so it does not match D).

    This file is the lane-2 execution of that measurement, in Lean,
    against the repo's own encoder/decoder (no JS, no new entry):

    * `packMSB`: D's 46-bit product encoding, MSB-first, padded with
      trailing zeros to 6 bytes. The byte list is pinned by `decide`
      against the product `encodeCode`, so the measurement is anchored
      to the repo, not to astra's JS bytes.
    * `unpackFirstN`: the boundary unpack — exact byte count
      `⌈n/8⌉`, trailing unused bits all zero, else `none`.
    * `decodeBounded`: unpack, then the product `decodeCode` on the
      first `n` bits only, then an explicit full-consumption check
      (the decoded program must re-encode to exactly `n` bits).

    Results (all `decide`-pinned): packing-only is `×○○○○` exactly
    as astra predicted; the full boundary judgment is 42 → `none`
    (packing), 45 → `none` (truncated instruction), 46 → D exactly,
    47 → `none`, 48 → `none`; the repacked 42 (last byte `0x00`) is
    formally `○` but decodes to D's first 6 instructions only, i.e.
    a different program, not D.

    Scope: host-side Lean checks only (Lean 4.36.0). Comparison
    model only; no `src/` change, no decoder change, no verifier or
    trust-boundary change. The prototype function itself is lane 1's
    assignment (this patrol does the D measurement, not lane 1's
    function). QEMU side untouched (R68-3). -/

open AxiomLang AxiomVM AxiomProofs.EndToEnd

set_option maxRecDepth 10000

/-- Pad a bit chunk to 8 bits with trailing zeros (MSB-first). -/
def pad8 (bits : List Bool) : List Bool :=
  bits ++ List.replicate (8 - bits.length) false

/-- One byte from an MSB-first bit chunk (short chunks are padded
    with trailing zeros by `pad8`). -/
def bitsToByte (bits : List Bool) : Nat :=
  (pad8 bits).foldl (fun acc b => acc * 2 + (if b then 1 else 0)) 0

/-- Pack a bitstream MSB-first into bytes, padding the last byte
    with trailing zeros. Fuel is the byte count plus one. -/
def packMSBGo : Nat → List Bool → List Nat
  | _, [] => []
  | 0, _ => []
  | n + 1, bits => bitsToByte (bits.take 8) :: packMSBGo n (bits.drop 8)

/-- MSB-first byte packing of a bitstream. -/
def packMSB (bits : List Bool) : List Nat :=
  packMSBGo ((bits.length + 7) / 8 + 1) bits

/-- One byte to its 8 MSB-first bits. -/
def byteToBits (b : Nat) : List Bool :=
  (List.range 8).map fun i => (b / 2 ^ (7 - i)) % 2 = 1

/-- Unpack bytes to a bitstream (MSB-first). -/
def unpackBytes (bytes : List Nat) : List Bool :=
  bytes.flatMap byteToBits

/-- Boundary unpack: exactly `⌈n/8⌉` bytes, every byte < 256,
    trailing unused bits (positions `n .. 8*len-1`) all zero, else
    `none`. Returns the first `n` bits. The byte-range guard is
    load-bearing (lane 3 round 79, R79-3): without it, `byteToBits`
    depends only on `b % 256`, so byte 276 unpacks exactly like byte
    20 and byte 256 like byte 0, and out-of-range lists alias
    in-range ones. This matches the product prototype's guard (ii)
    in `decodeWire` (`proofs/AxiomProofs/WireBoundary.lean`). -/
def unpackFirstN (bytes : List Nat) (n : Nat) : Option (List Bool) :=
  if !(bytes.all (· < 256)) then none
  else if bytes.length != (n + 7) / 8 then none
  else
    let bits := unpackBytes bytes
    if (bits.drop n).all (· == false) then some (bits.take n) else none

/-- Packing validity alone: exact byte count and zero unused bits. -/
def packingValid (bytes : List Nat) (n : Nat) : Bool :=
  match unpackFirstN bytes n with
  | some _ => true
  | none => false

/-- Boundary decode: unpack, pass only the first `n` bits to the
    product `decodeCode`, and require full consumption (the decoded
    program must re-encode to exactly `n` bits). -/
def decodeBounded (bytes : List Nat) (n : Nat) : Option (List Instr) :=
  match unpackFirstN bytes n with
  | none => none
  | some bits =>
      match decodeCode bits with
      | none => none
      | some code => if (encodeCode code).length = n then some code else none

/-- D's 6 bytes, MSB-first, from the product encoding. -/
def dBytes : List Nat := packMSB (encodeCode codeAdd)

/-- D's encoding is 46 bits. -/
theorem dBits_length : (encodeCode codeAdd).length = 46 := by decide

/-- D's 6 bytes, MSB-first, pinned against the product encoder.
    The last byte is `0x10` = 16, exactly astra's t29 seq20 note. -/
theorem dBytes_value : dBytes = [20, 44, 130, 225, 121, 16] := by decide

/-- Packing-only contrast (astra's JS prediction `×○○○○`):
    42 fails (unused bit 43 is `1` in the last byte `0x10`);
    45/46/47/48 pass (their unused bits are all `0`). -/
theorem dPacking_contrast :
    packingValid dBytes 42 = false ∧
    packingValid dBytes 45 = true ∧
    packingValid dBytes 46 = true ∧
    packingValid dBytes 47 = true ∧
    packingValid dBytes 48 = true := by decide

/-- Full boundary judgment: 42 → `none` (packing), 45 → `none`
    (truncated final instruction), 46 → D exactly,
    47/48 → `none` (trailing bits form no instruction). -/
theorem dDecodeBounded_contrast :
    decodeBounded dBytes 42 = none ∧
    decodeBounded dBytes 45 = none ∧
    decodeBounded dBytes 46 = some codeAdd ∧
    decodeBounded dBytes 47 = none ∧
    decodeBounded dBytes 48 = none := by decide

/-- Repacked 42 (last byte `0x00`): formally `○` on packing, but
    decodes to D's first 6 instructions only — a different program,
    not D (the last `add` is missing). -/
theorem dRepacked42 :
    packingValid (dBytes.take 5 ++ [0]) 42 = true ∧
    decodeBounded (dBytes.take 5 ++ [0]) 42 =
      some [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add] ∧
    decodeBounded (dBytes.take 5 ++ [0]) 42 ≠ some codeAdd := by decide

/-- Summary: the boundary prototype's semantics on D, in one
    theorem. Packing-only `×○○○○`, full judgment `none/none/D/
    none/none`, and the repacked-42 formal-`○` that is not D. -/
theorem declaredLengthContrast80 :
    dBytes = [20, 44, 130, 225, 121, 16] ∧
    packingValid dBytes 42 = false ∧
    packingValid dBytes 45 = true ∧
    decodeBounded dBytes 46 = some codeAdd ∧
    decodeBounded (dBytes.take 5 ++ [0]) 42 ≠ some codeAdd :=
  ⟨dBytes_value, dPacking_contrast.1, dPacking_contrast.2.1,
    dDecodeBounded_contrast.2.2.1, dRepacked42.2.2⟩

#print axioms dPacking_contrast
#print axioms dDecodeBounded_contrast
#print axioms dRepacked42
#print axioms declaredLengthContrast80

/-- R79-3 fix (lane 3 round 79): out-of-range bytes no longer alias
    in-range ones. D's bytes with the first byte 276 (aliasing 20)
    or the last byte 272 (aliasing 16) decode to nothing at 46. -/
theorem decodeBounded_byteRange_alias_refused :
    decodeBounded [276, 44, 130, 225, 121, 16] 46 = none ∧
    decodeBounded [20, 44, 130, 225, 121, 272] 46 = none := by
  exact ⟨by decide, by decide⟩

#print axioms decodeBounded_byteRange_alias_refused
