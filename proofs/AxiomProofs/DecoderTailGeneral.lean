import AxiomProofs.DecoderPhantomWindow
import AxiomVM.Encoding

/-! # Trailing bits, fully general (lane 1, round 99)

Lane 1 round 97 (`DecoderPhantomWindow.lean`) characterised trailing
ZERO bits for every program (`5 * m + r`): they decode iff `r = 0`,
as `m` phantom `.pushNat 0` instructions. It left explicitly unproven
the wider rule of which the zero window is a special case: lane 3
round 76 R76-1 showed a 4-bit `.add` tail is also a phantom, and
that 6 of the 16 four-bit tails decode. This file closes that item.

Main theorem `decodeCode_append`: for EVERY program `code` and EVERY
trailing bitstring `t`,

  decodeCode (encodeCode code ++ t) = (decodeCode t).map (code ++ ·)

i.e. decoding a program followed by a tail is exactly decoding the
tail on its own and appending the result. The tail is a phantom
iff it decodes on its own; the program contributes nothing to the
tail's fate and the tail contributes nothing to the program's.

The proof goes through two fuel lemmas, following the round-95/97
pattern: (1) fuel above the input length changes nothing
(`decodeCodeFuel_eq_length`), because each instruction consumes at
least its 4-bit tag, so the decoder never runs out of fuel on a
well-formed prefix; (2) peeling the program's instructions off the
front leaves exactly the tail's fuel (`decodeCodeFuel_encodeCode_append`).

Corollary `fourBitTail_decode_count`: exactly 6 of the 16 four-bit
tails decode (the six no-immediate instructions `.add`, `.sub`,
`.mul`, `.lt`, `.eqNat`, `.select`); the other 10 are rejected
(truncated immediate or unassigned tag). Each is pinned as a
theorem over EVERY program, so e.g. C followed by a 4-bit `.add`
tail decodes to `codeC ++ [.add]` (lane 3 round 76 R76-1, as an
instance — `codeC` itself is defined in lane 3's test files, not
here).

NOT claimed here: which of two accepted readings the sender
'meant' (n-authentication, R77-2, item 87, still open); that a
phantom program is reachable from `Raw` (still unproven); the
design decision — strip padding at the transport layer vs reject
it in the decoder (proposal P, lane 1 round 94) — which stays open
for astra / Ren. No `src/` change, no verifier or trust-boundary
change. All theorems below are proved, no `sorry` / `admit`.
-/

namespace AxiomProofs.DecoderTailGeneral

open AxiomLang AxiomVM
open AxiomProofs.DecoderPaddingGeneral
open AxiomProofs.DecoderPhantomWindow

/-- Fuel above the input length changes nothing. -/
theorem decodeCodeFuel_eq_length :
    ∀ (f : Nat) (bits : List Bool), bits.length ≤ f →
      decodeCodeFuel f bits = decodeCodeFuel bits.length bits := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
      intro bits h
      cases hf : f with
      | zero =>
          have hb : bits = [] := by
            cases bits with
            | nil => rfl
            | cons b bs => simp only [List.length_cons] at h; omega
          subst hb
          rfl
      | succ f' =>
          cases bits with
          | nil => rfl
          | cons b bs =>
              have hbs : bs.length ≤ f' := by
                simp only [List.length_cons] at h
                omega
              cases hi : decodeInstr (b :: bs) with
              | none =>
                  simp only [List.length_cons, decodeCodeFuel, hi]
              | some p =>
                  obtain ⟨i, rest⟩ := p
                  have hcanon := decodeInstr_canonical hi
                  have hlenEq : (b :: bs).length
                      = (encodeInstr i).length + rest.length := by
                    rw [hcanon, List.length_append]
                  have hge := encodeInstr_length_ge i
                  have hrest_f' : rest.length ≤ f' := by
                    simp only [List.length_cons] at hlenEq h ⊢
                    omega
                  have hrest_bs : rest.length ≤ bs.length := by
                    simp only [List.length_cons] at hlenEq
                    omega
                  simp only [List.length_cons, decodeCodeFuel, hi]
                  rw [ih f' (by omega) rest hrest_f',
                      ih bs.length (by omega) rest hrest_bs]

/-- Fuel lemma: peeling the program's instructions off the front
    leaves exactly the tail's fuel. -/
theorem decodeCodeFuel_encodeCode_append (code : List Instr) (t : List Bool) :
    ∀ (f : Nat), decodeCodeFuel (code.length + f) (encodeCode code ++ t)
      = (decodeCodeFuel f t).map (code ++ ·) := by
  induction code with
  | nil =>
      intro f
      simp [encodeCode]
  | cons i code ih =>
      intro f
      have hfuel : (i :: code).length + f = code.length + f + 1 := by
        show code.length + 1 + f = code.length + f + 1
        omega
      rw [hfuel]
      have hne : encodeInstr i ++ (encodeCode code ++ t) ≠ [] := by
        cases i <;> simp [encodeInstr]
      have happ : encodeCode (i :: code) ++ t
          = encodeInstr i ++ (encodeCode code ++ t) := by
        simp [encodeCode, List.append_assoc]
      rw [happ]
      cases hbits : encodeInstr i ++ (encodeCode code ++ t) with
      | nil => exact absurd hbits hne
      | cons b bs =>
          show (match decodeInstr (b :: bs) with
                | some (j, rest) => (decodeCodeFuel (code.length + f) rest).map (j :: ·)
                | none => none) = _
          rw [← hbits, decodeInstr_encodeInstr_append]
          simp only [ih f, Option.map_map, Function.comp_def, List.cons_append]

/-- A trailing bitstring decodes exactly as it decodes on its own:
    the program contributes nothing to the tail's fate and the tail
    contributes nothing to the program's. -/
theorem decodeCode_append (code : List Instr) (t : List Bool) :
    decodeCode (encodeCode code ++ t) = (decodeCode t).map (code ++ ·) := by
  show decodeCodeFuel (encodeCode code ++ t).length
      (encodeCode code ++ t) = _
  have hge := encodeCode_length_ge code
  have hlen : (encodeCode code ++ t).length
      = code.length + ((encodeCode code).length - code.length + t.length) := by
    simp only [List.length_append]
    omega
  rw [hlen, decodeCodeFuel_encodeCode_append]
  have hle : t.length ≤ (encodeCode code).length - code.length + t.length := by
    omega
  rw [decodeCodeFuel_eq_length _ _ hle]
  rfl

#print axioms decodeCode_append

/-! ## Four-bit tails: exactly 6 of 16 decode -/

/-- All 16 four-bit tails. -/
def allFourBitTails : List (List Bool) :=
  [[false, false, false, false], [false, false, false, true],
   [false, false, true, false], [false, false, true, true],
   [false, true, false, false], [false, true, false, true],
   [false, true, true, false], [false, true, true, true],
   [true, false, false, false], [true, false, false, true],
   [true, false, true, false], [true, false, true, true],
   [true, true, false, false], [true, true, false, true],
   [true, true, true, false], [true, true, true, true]]

/-- Exactly 6 of the 16 four-bit tails decode (lane 3 round 76
    R76-1's count, now pinned as a computation). -/
theorem fourBitTail_decode_count :
    (allFourBitTails.filter (fun t => (decodeCode t).isSome)).length = 6 := by
  decide

/-- The six decodable four-bit tails, for every program. -/
theorem decodeCode_append_tail_add (code : List Instr) :
    decodeCode (encodeCode code ++ [false, true, false, false])
      = some (code ++ [.add]) := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_sub (code : List Instr) :
    decodeCode (encodeCode code ++ [false, true, false, true])
      = some (code ++ [.sub]) := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_mul (code : List Instr) :
    decodeCode (encodeCode code ++ [false, true, true, false])
      = some (code ++ [.mul]) := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_lt (code : List Instr) :
    decodeCode (encodeCode code ++ [false, true, true, true])
      = some (code ++ [.lt]) := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_eqNat (code : List Instr) :
    decodeCode (encodeCode code ++ [true, false, false, false])
      = some (code ++ [.eqNat]) := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_select (code : List Instr) :
    decodeCode (encodeCode code ++ [true, false, false, true])
      = some (code ++ [.select]) := by
  rw [decodeCode_append]
  rfl

/-- The ten rejected four-bit tails, for every program:
    truncated immediates (`0000`, `0001`, `0010`, `0011`) and
    unassigned tags (`1010`–`1111`). -/
theorem decodeCode_append_tail_reject_pushNat (code : List Instr) :
    decodeCode (encodeCode code ++ [false, false, false, false]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_pushInt (code : List Instr) :
    decodeCode (encodeCode code ++ [false, false, false, true]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_pushBool (code : List Instr) :
    decodeCode (encodeCode code ++ [false, false, true, false]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_load (code : List Instr) :
    decodeCode (encodeCode code ++ [false, false, true, true]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_1010 (code : List Instr) :
    decodeCode (encodeCode code ++ [true, false, true, false]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_1011 (code : List Instr) :
    decodeCode (encodeCode code ++ [true, false, true, true]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_1100 (code : List Instr) :
    decodeCode (encodeCode code ++ [true, true, false, false]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_1101 (code : List Instr) :
    decodeCode (encodeCode code ++ [true, true, false, true]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_1110 (code : List Instr) :
    decodeCode (encodeCode code ++ [true, true, true, false]) = none := by
  rw [decodeCode_append]
  rfl

theorem decodeCode_append_tail_reject_1111 (code : List Instr) :
    decodeCode (encodeCode code ++ [true, true, true, true]) = none := by
  rw [decodeCode_append]
  rfl

#print axioms decodeCodeFuel_eq_length
#print axioms decodeCodeFuel_encodeCode_append
#print axioms fourBitTail_decode_count
#print axioms decodeCode_append_tail_add
#print axioms decodeCode_append_tail_reject_1111

end AxiomProofs.DecoderTailGeneral
