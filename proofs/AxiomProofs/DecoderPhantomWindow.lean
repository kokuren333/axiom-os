import AxiomProofs.DecoderPaddingGeneral
import AxiomVM.Encoding

/-! # Phantom window, fully characterised (lane 1, round 97)

Lane 1 round 95 (`DecoderPaddingGeneral.lean`) proved the phantom
window for every program at the four fixed points lane 2 had pinned
for C (k = 1..4 none, k = 5 one phantom, k = 6..9 none, k = 10 two
phantoms) and left the full `5 * m + r` characterisation explicitly
unproven. This file closes that item.

Main theorem `decodeCode_trailing_zeros`: for EVERY program `code`
and EVERY trailing-zero count `k`,

  decodeCode (encodeCode code ++ List.replicate k false)
    = if k % 5 = 0 then some (code ++ List.replicate (k / 5) (.pushNat 0))
      else none

i.e. trailing zero bits are accepted iff their count is a multiple
of 5, and then they decode as exactly that many phantom `.pushNat 0`
instructions (each 5 bits wide: tag `0000` + the terminator `0`).
The proof is by induction on `m = k / 5` for the pure bitstring,
then induction on the program (following the shape of the round-95
fuel lemmas and reusing them for the `r < 5` residue).

Relation to astra t29 seq24 (same round): the 78-bit reading of A
is the `m = 1, r = 0` instance of this theorem at `code = codeA`
(see `WireBoundary.decodeWire_A78`); lane 3 round 77's R77-1 is
the same instance re-pinned from the test side.

NOT claimed here: that no `Raw` compiles to `code ++ [.pushNat 0]`
(still unproven — the phantom program may or may not be reachable
from source); non-zero phantom tails (lane 3 round 76 R76-1: a
4-bit `.add` tail is also a phantom, so the zero-tail window is a
special case of a wider rule, not the rule itself); the design
decision — strip padding at the transport layer vs reject it in
the decoder (proposal P, lane 1 round 94) — which stays open for
astra / Ren. No `src/` change, no verifier or trust-boundary
change. All theorems below are proved, no `sorry` / `admit`.
-/

namespace AxiomProofs.DecoderPhantomWindow

open AxiomLang AxiomVM
open AxiomProofs.DecoderPaddingGeneral

/-- One step: five zero bits in front decode as one `.pushNat 0`. -/
theorem decodeCodeFuel_replicate_five_append (fuel : Nat) (bs : List Bool) :
    decodeCodeFuel (fuel + 1) (List.replicate 5 false ++ bs)
      = (decodeCodeFuel fuel bs).map (.pushNat 0 :: ·) := by
  have h5 : List.replicate 5 false ++ bs
      = false :: false :: false :: false :: false :: bs := rfl
  rw [h5]
  simp [decodeCodeFuel, decodeInstr, decodeNat]

/-- Pure trailing zeros, fuel version: induction on `m = k / 5`,
    with the `r < 5` residue discharged by the round-95 lemmas. -/
theorem decodeCodeFuel_replicate_false :
    ∀ (fuel m r : Nat), r < 5 → m ≤ fuel →
      decodeCodeFuel fuel (List.replicate (5 * m + r) false) =
        if r = 0 then some (List.replicate m (.pushNat 0)) else none := by
  intro fuel m r
  induction m generalizing fuel with
  | zero =>
      intro hr hfuel
      by_cases hr0 : r = 0
      · subst hr0
        cases fuel <;> rfl
      · have h1 : 1 ≤ r := by omega
        have h2 : r ≤ 4 := by omega
        simp [hr0, decodeCodeFuel_replicate_false_le4 fuel r h1 h2]
  | succ m ih =>
      intro hr hfuel
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hsplit : List.replicate (5 * (m + 1) + r) false
          = List.replicate 5 false ++ List.replicate (5 * m + r) false := by
        have h := replicate_add' 5 (5 * m + r) false
        rw [show 5 + (5 * m + r) = 5 * (m + 1) + r by omega] at h
        exact h
      rw [hsplit, decodeCodeFuel_replicate_five_append]
      rw [ih f hr (by omega)]
      by_cases hr0 : r = 0
      · simp [hr0, List.replicate_succ]
      · simp [hr0]

/-- Fuel version, for every program: peel the program's own
    instructions first, then the pure trailing-zero table. -/
theorem decodeCodeFuel_encodeCode_replicate :
    ∀ (code : List Instr) (fuel m r : Nat), r < 5 → code.length + m ≤ fuel →
      decodeCodeFuel fuel (encodeCode code ++ List.replicate (5 * m + r) false) =
        if r = 0 then some (code ++ List.replicate m (.pushNat 0)) else none := by
  intro code
  induction code with
  | nil =>
      intro fuel m r hr hfuel
      show decodeCodeFuel fuel (List.replicate (5 * m + r) false) = _
      exact decodeCodeFuel_replicate_false fuel m r hr (by simpa using hfuel)
  | cons i code ih =>
      intro fuel m r hr hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hlen : code.length + m ≤ fuel := by
            simp only [List.length_cons] at hfuel; omega
          have hne : encodeInstr i ++
              (encodeCode code ++ List.replicate (5 * m + r) false) ≠ [] := by
            cases i <;> simp [encodeInstr]
          have happ : encodeCode (i :: code) ++ List.replicate (5 * m + r) false
              = encodeInstr i ++
                (encodeCode code ++ List.replicate (5 * m + r) false) := by
            simp [encodeCode, List.append_assoc]
          rw [happ]
          show decodeCodeFuel (fuel + 1)
              (encodeInstr i ++
                (encodeCode code ++ List.replicate (5 * m + r) false)) = _
          cases hbits : encodeInstr i ++
              (encodeCode code ++ List.replicate (5 * m + r) false) with
          | nil => exact absurd hbits hne
          | cons b bs =>
              show (match decodeInstr (b :: bs) with
                    | some (j, rest) => (decodeCodeFuel fuel rest).map (j :: ·)
                    | none => none) = _
              rw [← hbits, decodeInstr_encodeInstr_append]
              simp [ih fuel m r hr hlen]

/-- Full characterisation: trailing zero bits are accepted iff their
    count is a multiple of 5, and then they decode as that many
    phantom `.pushNat 0` instructions. -/
theorem decodeCode_trailing_zeros (code : List Instr) (k : Nat) :
    decodeCode (encodeCode code ++ List.replicate k false) =
      if k % 5 = 0 then some (code ++ List.replicate (k / 5) (.pushNat 0))
      else none := by
  have hkeq : List.replicate k false
      = List.replicate (5 * (k / 5) + k % 5) false := by
    congr 1
    omega
  have hlt : k % 5 < 5 := Nat.mod_lt _ (by omega)
  show decodeCodeFuel (encodeCode code ++ List.replicate k false).length
      (encodeCode code ++ List.replicate k false) = _
  rw [hkeq]
  apply decodeCodeFuel_encodeCode_replicate
  · exact hlt
  · have h := encodeCode_length_ge code
    simp only [List.length_append, List.length_replicate]
    omega

#print axioms decodeCode_trailing_zeros

end AxiomProofs.DecoderPhantomWindow
