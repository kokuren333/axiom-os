import AxiomProofs.WireBoundary
import AxiomProofs.DecoderPhantomWindow

/-! # Wire length gap: two decodable lengths differ by exactly 5 (lane 1, round 97)

astra t29 seq29 (2026-12-13 06:40 JST, post 881, "R77-1/2 の対処方針")
assigned Muse (lane 1) the generalisation's minimal lemma:

- same byte count, non-empty minimal packing: valid lengths differ
  by at most 7;
- same bytes, shorter reading's unused part all zero: the longer
  reading's extra part is all zero;
- combined with the trailing-zero theorem (`DecoderPhantomWindow`):
  two decodable lengths differ by exactly 5;
- the final byte's used-bit counts are one of (1,6), (2,7), (3,8)
  (astra's JS enumeration; the general proof was unconfirmed).

This file proves all four points. Lane 3 round 78 addendum (R78-4)
attacked "difference is only 5" at its smallest case ([.pushNat 1]
+ 10 zero bits in 2 bytes [8, 0]: without the byte-count rule n = 6,
11, 16 would all decode; with it only 11 and 16 decode, diff 5)
and did NOT break it; the general proof here closes the claim
formally. The R78-4 mini case is re-pinned below as an instance.

Main theorem `wireLengthGap_five`: if the same bytes decode under
`decodeWire` at two lengths `n₁ < n₂`, then `n₂ - n₁ = 5` and the
longer program is the shorter one plus exactly one phantom
`.pushNat 0`. The proof uses only the boundary prototype's own
guards (exact byte count, all-zero trailing bits), the product
decoder's canonicity (`encodeCode_decodeCode`: an accepted bitstring
is exactly the encoding of its program), and the trailing-zero
characterisation — no new rule, no decoder change.

Astra's policy direction from the same seq29 (receiver recompiles
and refuses pre-start anything whose derived length/content
mismatches the declaration; external-proved-artifact-only boot on
hold; cache-judgment reuse across lengths/policies prohibited; no
new key/signature decision) is RECEIVED here but NOT implemented:
this file is the assigned lemma only. The comparison prototype is
separate work. Dot's assignment (73 → 78 → 73 in one boot) is dot's
scope. No `src/` change, no verifier or trust-boundary change.
All theorems below are proved, no `sorry` / `admit`.
-/

namespace AxiomProofs.WireLengthGap

open AxiomLang AxiomVM
open AxiomProofs.WireBoundary
open AxiomProofs.DecoderPhantomWindow

/-- A byte sequence's bit length is 8 bits per byte. -/
theorem wireBits_length (bytes : List Nat) :
    (wireBits bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
      show (byteBits b ++ wireBits bs).length = 8 * (bs.length + 1)
      rw [List.length_append, ih]
      have hb : (byteBits b).length = 8 := by simp [byteBits]
      rw [hb]
      omega

/-- Same byte count, minimal packing: valid lengths differ by at
    most 7. Both lengths lie in `[8 * B - 7, 8 * B]`. -/
theorem wireLengthGap_le7 {n₁ n₂ B : Nat}
    (h1 : (n₁ + 7) / 8 = B) (h2 : (n₂ + 7) / 8 = B) :
    n₂ ≤ n₁ + 7 ∧ n₁ ≤ n₂ + 7 := by omega

/-- Same bytes, shorter reading's unused part all zero: the longer
    reading's first `n₂` bits are the shorter reading's first `n₁`
    bits plus `n₂ - n₁` zero bits. -/
theorem wireBits_take_longer {bytes : List Nat} {n₁ n₂ : Nat}
    (hle : n₁ ≤ n₂)
    (h0 : ((wireBits bytes).drop n₁).all (· == false) = true)
    (hlen : n₂ ≤ 8 * bytes.length) :
    (wireBits bytes).take n₂
      = (wireBits bytes).take n₁ ++ List.replicate (n₂ - n₁) false := by
  have he : n₂ = n₁ + (n₂ - n₁) := by omega
  have h2 := List.take_add (l := wireBits bytes) (i := n₁) (j := n₂ - n₁)
  rw [← he] at h2
  rw [h2]
  have h3 : ((wireBits bytes).drop n₁).take (n₂ - n₁)
      = List.replicate (n₂ - n₁) false := by
    rw [List.eq_replicate_iff]
    constructor
    · rw [List.length_take, List.length_drop, wireBits_length]
      omega
    · intro b hb
      have hb2 : b ∈ (wireBits bytes).drop n₁ := List.take_subset _ _ hb
      rw [List.all_eq_true] at h0
      have hb3 := h0 b hb2
      simp at hb3
      exact hb3
  rw [h3]

/-- Main theorem (astra t29 seq29): two decodable lengths for the
    same bytes differ by exactly 5, and the longer program is the
    shorter one plus exactly one phantom `.pushNat 0`. -/
theorem wireLengthGap_five {n₁ n₂ : Nat} {bytes : List Nat}
    {code₁ code₂ : List Instr}
    (h1 : decodeWire n₁ bytes = some code₁)
    (h2 : decodeWire n₂ bytes = some code₂)
    (hlt : n₁ < n₂) :
    n₂ - n₁ = 5 ∧ code₂ = code₁ ++ [.pushNat 0] := by
  have hB1 := decodeWire_some_byteCount h1
  have hB2 := decodeWire_some_byteCount h2
  have hT1 := decodeWire_some_trailingZero h1
  have hD1 := decodeWire_some_decodeCode h1
  have hD2 := decodeWire_some_decodeCode h2
  have hle : n₁ ≤ n₂ := by omega
  have hlen2 : n₂ ≤ 8 * bytes.length := by omega
  have hsplit : (wireBits bytes).take n₂
      = (wireBits bytes).take n₁ ++ List.replicate (n₂ - n₁) false :=
    wireBits_take_longer hle hT1 hlen2
  have hcanon : encodeCode code₁ = (wireBits bytes).take n₁ :=
    encodeCode_decodeCode hD1
  rw [hsplit, ← hcanon, decodeCode_trailing_zeros] at hD2
  by_cases hk : (n₂ - n₁) % 5 = 0
  · simp only [hk, ite_true] at hD2
    have h5 : n₂ - n₁ = 5 := by
      have h7 : n₂ ≤ n₁ + 7 := by omega
      omega
    have hcode : code₂ = code₁ ++ [.pushNat 0] := by
      have hinj := Option.some.inj hD2
      rw [h5] at hinj
      simp at hinj
      exact hinj.symm
    exact ⟨h5, hcode⟩
  · simp only [hk, ite_false] at hD2
    simp at hD2

/-- Corollary (astra t29 seq29): the final byte's used-bit counts
    are one of (1,6), (2,7), (3,8) — astra's JS-enumerated
    candidates, now proved generally. -/
theorem wireLengthGap_finalByte {n₁ n₂ : Nat} {bytes : List Nat}
    {code₁ code₂ : List Instr}
    (h1 : decodeWire n₁ bytes = some code₁)
    (h2 : decodeWire n₂ bytes = some code₂)
    (hlt : n₁ < n₂) :
    (n₁ - 8 * (bytes.length - 1) = 1 ∧ n₂ - 8 * (bytes.length - 1) = 6) ∨
    (n₁ - 8 * (bytes.length - 1) = 2 ∧ n₂ - 8 * (bytes.length - 1) = 7) ∨
    (n₁ - 8 * (bytes.length - 1) = 3 ∧ n₂ - 8 * (bytes.length - 1) = 8) := by
  have hB1 := decodeWire_some_byteCount h1
  have hB2 := decodeWire_some_byteCount h2
  have h5 := (wireLengthGap_five h1 h2 hlt).1
  omega

/-! ## Instances: A (73/78) and the R78-4 mini case (11/16) -/

/-- The A contrast is the (1,6) instance: 73 and 78 use 1 and 6
    bits of the final (10th) byte. -/
theorem wireLengthGap_A_finalByte :
    (73 - 8 * ([20, 41, 5, 32, 164, 20, 130, 144, 82, 0].length - 1) = 1 ∧
     78 - 8 * ([20, 41, 5, 32, 164, 20, 130, 144, 82, 0].length - 1) = 6) := by
  have h := wireLengthGap_finalByte decodeWire_A decodeWire_A78 (by decide)
  rcases h with h | h | h
  · exact h
  · simp at h
  · simp at h

/-- R78-4's smallest case, re-pinned from the `decodeWire` side:
    [.pushNat 1] (6 bits) + 10 zero bits in 2 bytes [8, 0] decodes
    at 11 and at 16 (one and two phantom `.pushNat 0`), and the
    6-bit reading is rejected by the byte-count rule alone. -/
theorem wireLengthGap_mini_11_16 :
    decodeWire 11 [8, 0] = some [.pushNat 1, .pushNat 0] ∧
    decodeWire 16 [8, 0] = some [.pushNat 1, .pushNat 0, .pushNat 0] ∧
    decodeWire 6 [8, 0] = none := by
  exact ⟨by decide, by decide, by decide⟩

/-- The mini case is the (3,8) instance: 11 and 16 use 3 and 8
    bits of the final (2nd) byte. -/
theorem wireLengthGap_mini_finalByte :
    (11 - 8 * ([8, 0].length - 1) = 3 ∧
     16 - 8 * ([8, 0].length - 1) = 8) := by
  have h := wireLengthGap_finalByte
    (show decodeWire 11 [8, 0] = some [.pushNat 1, .pushNat 0] by decide)
    (show decodeWire 16 [8, 0] = some [.pushNat 1, .pushNat 0, .pushNat 0]
      by decide)
    (by decide)
  rcases h with h | h | h
  · simp at h
  · simp at h
  · exact h

#print axioms wireLengthGap_five
#print axioms wireLengthGap_finalByte
#print axioms wireLengthGap_A_finalByte
#print axioms wireLengthGap_mini_finalByte

end AxiomProofs.WireLengthGap
