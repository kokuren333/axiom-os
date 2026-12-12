import AxiomProofs.WireBoundary
import AxiomProofs.WireLengthGap

/-! # Receiver-recompile comparison prototype (lane 1, round 98)

astra t29 seq29 (2026-12-13 06:40 JST, post 881, "R77-1/2 の対処方針")
gave the priority direction: **the receiver recompiles, and refuses
before starting anything whose derived length/content mismatches the
declaration**. This file builds that comparison prototype on top of
the boundary prototype (`decodeWire`, `proofs/AxiomProofs/WireBoundary.lean`).
It is comparison evidence only: it does NOT change `decodeCode`, it
does NOT replace the formal gate, and it is NOT in `tests/` (same gate
attribution as `WireBoundary`: the gate driver never executes files
under `proofs/`, so this prototype cannot silently become part of the
formal gate; promotion needs an astra decision + Ren approval).

The receiver's rule (`receiverAccept`):
- decode the wire with `decodeWire n bytes` (exact byte count,
  all-zero trailing bits, first `n` bits fully consumed by the
  existing `decodeCode`);
- recompile the decoded program with the product encoder
  (`encodeCode`) and compare against the first `n` wire bits;
- accept only if the recompile matches the declaration, i.e. the
  derived length `(encodeCode code).length` equals the declared `n`
  AND the derived content `encodeCode code` equals the first `n`
  wire bits. Otherwise refuse before starting.

What the theorems show:
- the recompile comparison is *equivalent* to the boundary check
  (`receiverAccept_of_decodeWire` + `receiverAccept_true_decodeWire`):
  no well-formed input is newly rejected, and no acceptance escapes
  the boundary — because the product decoder is canonical
  (`encodeCode_decodeCode`: an accepted bitstring is exactly the
  encoding of its program). The comparison therefore adds a
  *derivation* (length/content come from the receiver's own recompile
  output, not from the declaration) without changing the acceptance
  set. The declaration is still untrusted input; the receiver's
  judgment is its own recompile.
- the derived length is the declared length
  (`receiverAccept_recompile_length`): acceptance pins
  `(encodeCode code).length = n`.
- two accepted lengths for the same bytes still differ by exactly 5
  (`receiverAccept_two_lengths_gap`, from `wireLengthGap_five`):
  the receiver accepts both 73 and 78 for A's bytes, as two *different*
  valid inputs (astra seq29 adoption), and the longer program is the
  shorter one plus exactly one phantom `.pushNat 0`.

NOT claimed: that the receiver can tell which of two accepted
readings the sender "meant" (it cannot — that is the n-authentication
question, R77-2, unverified item 87, still open); that recompile
comparison authenticates provenance (it does not — matching alone
asserts nothing about where the bytes came from); execution
permission for the empty program (separate judgment, as in
`WireBoundary`); cache behaviour across lengths/policies (astra
seq29 prohibits judgment reuse; this prototype keeps no cache).
No `src/` change, no verifier or trust-boundary change. All theorems
below are `decide` pins or short proofs from the definitions; no
`sorry` / `admit`.
-/

namespace AxiomProofs.ReceiverRecompile

open AxiomLang AxiomVM
open AxiomProofs.WireBoundary
open AxiomProofs.WireLengthGap

/-- The receiver's comparison: decode with the boundary prototype,
    then recompile the decoded program and require the recompile to
    match the first `n` wire bits exactly. `false` unless the
    boundary accepts AND the recompile agrees. -/
def receiverAccept (n : Nat) (bytes : List Nat) : Bool :=
  match decodeWire n bytes with
  | some code => encodeCode code == (wireBits bytes).take n
  | none => false

/-! ## Pins: the canonical programs, accepted and refused -/

/-- A (73 bits) is accepted: its recompile is exactly its 73 bits. -/
theorem receiverAccept_A73 :
    receiverAccept 73 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = true := by
  decide

/-- A + one phantom `.pushNat 0` (78 bits) is accepted too — as a
    *different* valid input (astra seq29 adoption: 73 and 78 are
    different valid inputs). The receiver's recompile derives the
    longer program from the same bytes; it cannot prefer 73 over 78
    from the bytes alone. -/
theorem receiverAccept_A78 :
    receiverAccept 78 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = true := by
  decide

/-- The neighbouring declared lengths for A's bytes are all refused:
    74–77 and 79–80 decode to nothing, so the recompile comparison
    never runs. -/
theorem receiverAccept_A_neighbours_reject :
    receiverAccept 74 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = false ∧
    receiverAccept 75 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = false ∧
    receiverAccept 76 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = false ∧
    receiverAccept 77 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = false ∧
    receiverAccept 79 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = false ∧
    receiverAccept 80 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = false := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- D (46 bits) is accepted. -/
theorem receiverAccept_D46 :
    receiverAccept 46 [20, 44, 130, 225, 121, 16] = true := by decide

/-- D's bytes claimed at 45 bits are refused (the final `add` tag is
    cut mid-way; the boundary already rejects, so the recompile
    comparison never runs). -/
theorem receiverAccept_D45 :
    receiverAccept 45 [20, 44, 130, 225, 121, 16] = false := by decide

/-- D repacked to a 42-bit claim is accepted — as D minus its final
    `add`, not as D. Length is part of the value. -/
theorem receiverAccept_D_repack42 :
    receiverAccept 42 [20, 44, 130, 225, 121, 0] = true := by decide

/-- D repacked to 47 bits (42 + 5 zero bits) is accepted as the
    42-bit program plus one phantom `.pushNat 0` — the (2,7) instance
    of the length-gap theorem. -/
theorem receiverAccept_D_repack47 :
    receiverAccept 47 [20, 44, 130, 225, 121, 0] = true := by decide

/-- C (84 bits) is accepted. -/
theorem receiverAccept_C84 :
    receiverAccept 84 [20, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64] = true := by
  decide

/-- C's 88-bit zero-padded wire form (the hex astra seq491 / dot's
    QEMU work actually sends, `14290520a4148290520a40`) is REFUSED:
    the 84-bit program plus 4 zero bits does not form an instruction
    (`decodeCode` rejects; r73-2 (2)). The receiver does not strip
    padding — who strips padding is still unpinned anywhere in the
    repo, and this prototype takes the strict reading. -/
theorem receiverAccept_C88_padded :
    receiverAccept 88 [20, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64] = false := by
  decide

/-- R78-4's mini case: [.pushNat 1] + 10 zero bits in 2 bytes [8, 0]
    is accepted at 11 and at 16 bits, refused at 6 (the byte-count
    rule alone rejects the 6-bit reading). -/
theorem receiverAccept_mini_11_16_6 :
    receiverAccept 11 [8, 0] = true ∧
    receiverAccept 16 [8, 0] = true ∧
    receiverAccept 6 [8, 0] = false := by
  exact ⟨by decide, by decide, by decide⟩

/-- The empty encoding is accepted as a wire form (execution
    permission is a separate judgment, as in `WireBoundary`). -/
theorem receiverAccept_empty : receiverAccept 0 [] = true := by decide

/-! ## General: the comparison is equivalent to the boundary check -/

/-- No well-formed input is newly rejected: if the boundary accepts,
    the recompile matches (the product decoder is canonical:
    `encodeCode_decodeCode` says an accepted bitstring is exactly
    the encoding of its program). -/
theorem receiverAccept_of_decodeWire {n : Nat} {bytes : List Nat}
    {code : List Instr} (h : decodeWire n bytes = some code) :
    receiverAccept n bytes = true := by
  have hD := decodeWire_some_decodeCode h
  have hcanon : encodeCode code = (wireBits bytes).take n :=
    encodeCode_decodeCode hD
  unfold receiverAccept
  rw [h]
  show (encodeCode code == (wireBits bytes).take n) = true
  rw [hcanon]
  exact beq_self_eq_true _

/-- No acceptance escapes the boundary: if the receiver accepts,
    the boundary accepted some program. -/
theorem receiverAccept_true_decodeWire {n : Nat} {bytes : List Nat}
    (h : receiverAccept n bytes = true) :
    ∃ code, decodeWire n bytes = some code := by
  unfold receiverAccept at h
  cases hdw : decodeWire n bytes with
  | none => simp [hdw] at h
  | some code => exact ⟨code, rfl⟩

/-- The receiver derives the length from its own recompile: if it
    accepts, the decoded program's encoding is exactly `n` bits
    long — the declared length, re-derived, not trusted. -/
theorem receiverAccept_recompile_length {n : Nat} {bytes : List Nat}
    (h : receiverAccept n bytes = true) :
    ∃ code, decodeWire n bytes = some code ∧ (encodeCode code).length = n := by
  obtain ⟨code, hdw⟩ := receiverAccept_true_decodeWire h
  refine ⟨code, hdw, ?_⟩
  have hD := decodeWire_some_decodeCode hdw
  have hcanon : encodeCode code = (wireBits bytes).take n :=
    encodeCode_decodeCode hD
  have hB := decodeWire_some_byteCount hdw
  rw [hcanon, List.length_take, wireBits_length]
  omega

/-- The receiver derives the content from its own recompile: if it
    accepts, the decoded program's encoding is exactly the first
    `n` wire bits. -/
theorem receiverAccept_recompile_content {n : Nat} {bytes : List Nat}
    (h : receiverAccept n bytes = true) :
    ∃ code, decodeWire n bytes = some code ∧
      encodeCode code = (wireBits bytes).take n := by
  obtain ⟨code, hdw⟩ := receiverAccept_true_decodeWire h
  exact ⟨code, hdw, encodeCode_decodeCode (decodeWire_some_decodeCode hdw)⟩

/-- Two accepted lengths for the same bytes differ by exactly 5
    (from `wireLengthGap_five`): the receiver accepts both readings
    as different valid inputs, and the longer program is the shorter
    one plus exactly one phantom `.pushNat 0`. -/
theorem receiverAccept_two_lengths_gap {n₁ n₂ : Nat} {bytes : List Nat}
    (h1 : receiverAccept n₁ bytes = true)
    (h2 : receiverAccept n₂ bytes = true) (hlt : n₁ < n₂) :
    n₂ - n₁ = 5 := by
  obtain ⟨code₁, hdw₁⟩ := receiverAccept_true_decodeWire h1
  obtain ⟨code₂, hdw₂⟩ := receiverAccept_true_decodeWire h2
  exact (wireLengthGap_five hdw₁ hdw₂ hlt).1

/-- The A contrast as a receiver judgment: both 73 and 78 are
    accepted, and they are different programs. -/
theorem receiverAccept_A73_ne_A78 :
    receiverAccept 73 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = true ∧
    receiverAccept 78 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] = true ∧
    decodeWire 73 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] ≠
      decodeWire 78 [20, 41, 5, 32, 164, 20, 130, 144, 82, 0] := by
  exact ⟨receiverAccept_A73, receiverAccept_A78, decodeWire_A73_ne_A78⟩

#print axioms receiverAccept_of_decodeWire
#print axioms receiverAccept_true_decodeWire
#print axioms receiverAccept_recompile_length
#print axioms receiverAccept_recompile_content
#print axioms receiverAccept_two_lengths_gap
#print axioms receiverAccept_A73
#print axioms receiverAccept_A78
#print axioms receiverAccept_C88_padded

end AxiomProofs.ReceiverRecompile
