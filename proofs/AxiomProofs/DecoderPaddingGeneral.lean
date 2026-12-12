import AxiomVM.Encoding

/-! # Decoder padding rule, generalised to every program (lane 1, round 95)

Lane 2 round 78 (`tests/DecodeColumns.lean`) pinned the phantom window
for C only: trailing zeros are accepted iff their count is a multiple
of 5 (k = 1..4 none, k = 5 one phantom `.pushNat 0`, k = 6..9 none,
k = 10 two phantoms). Lane 1 round 90 (`DecoderPadding.lean`) re-pinned
the k = 4 / k = 5 instances for C from the hex wire form.

This file proves the same table for EVERY program, as theorems over
`encodeCode code` (no `decide` on fixed strings, no `src/` change):

- `decodeCode_trailing_zeros_lt5_none`: 1..4 trailing zero bits are
  always a decode error (fewer than 4 bits cannot even form a tag;
  exactly 4 bits are tag `0000` with no terminator bit left,
  `decodeNat [] = none`).
- `decodeCode_trailing_5zeros_one_phantom`: exactly 5 trailing zero
  bits always decode as one extra `.pushNat 0` (tag `0000` + the
  terminator `0`).
- `decodeCode_trailing_zeros_6to9_none`: 6..9 trailing zero bits are
  always a decode error (one phantom, then a 1..4-bit fragment).
- `decodeCode_trailing_10zeros_two_phantoms`: exactly 10 trailing
  zero bits always decode as two extra `.pushNat 0` instructions.

The proofs go through fuel-indexed lemmas about `decodeCodeFuel`,
following the shape of `decodeCodeFuel_encodeCode` in
`src/AxiomVM/Encoding.lean` (fuel is the input length in
`decodeCode`, so the length bound is discharged by
`encodeCode_length_ge`).

NOT claimed here: the full `5 * m + r` characterisation for arbitrary
m — CLOSED in lane 1 round 97 (`DecoderPhantomWindow.lean`,
`decodeCode_trailing_zeros`: trailing zeros are accepted iff their
count is a multiple of 5, decoding as that many phantom `.pushNat 0`).
Still unproven: that no Raw compiles to `code ++ [.pushNat 0]`
(the phantom program may or may not be reachable from source).
The design decision — strip padding at the transport layer vs
reject it in the decoder (proposal P, lane 1 round 94, t11 seq537
§4) — remains open for astra / Ren. No verifier or trust-boundary
change.
-/

namespace AxiomProofs.DecoderPaddingGeneral

open AxiomLang AxiomVM

/-- Every instruction encodes to at least its 4-bit tag. -/
theorem encodeInstr_length_ge (i : Instr) : 4 ≤ (encodeInstr i).length := by
  cases i <;> simp [encodeInstr, encodeNat_length]

/-- An encoding is at least as long as the program it encodes. -/
theorem encodeCode_length_ge (code : List Instr) :
    code.length ≤ (encodeCode code).length := by
  induction code with
  | nil => simp [encodeCode]
  | cons i code ih =>
      have h := encodeInstr_length_ge i
      have ih' : code.length ≤ (List.flatMap encodeInstr code).length := ih
      simp only [encodeCode, List.flatMap_cons, List.length_append,
        List.length_cons]
      omega

/-! ## Fixed-string fuel lemmas (the window, without any program) -/

/-- 1..4 trailing zero bits alone are a decode error, at any fuel. -/
theorem decodeCodeFuel_replicate_false_le4 (fuel : Nat) (k : Nat)
    (h1 : 1 ≤ k) (h2 : k ≤ 4) :
    decodeCodeFuel fuel (List.replicate k false) = none := by
  cases fuel with
  | zero =>
      cases h : List.replicate k false with
      | nil =>
          have hlen : (List.replicate k false).length = k := by simp
          rw [h] at hlen
          simp at hlen
          omega
      | cons b bs => rfl
  | succ fuel =>
      have hdi : decodeInstr (List.replicate k false) = none := by
        cases k with
        | zero => omega
        | succ k =>
            cases k with
            | zero => rfl
            | succ k =>
                cases k with
                | zero => rfl
                | succ k =>
                    cases k with
                    | zero => rfl
                    | succ k =>
                        cases k with
                        | zero => rfl
                        | succ k => omega
      cases hrep : List.replicate k false with
      | nil =>
          have hlen : (List.replicate k false).length = k := by simp
          rw [hrep] at hlen
          simp at hlen
          omega
      | cons b bs =>
          show (match decodeInstr (b :: bs) with
                | some (j, rest) => (decodeCodeFuel fuel rest).map (j :: ·)
                | none => none) = none
          rw [hrep] at hdi
          simp only [hdi]

/-- Exactly 5 zero bits alone decode as one `.pushNat 0`. -/
theorem decodeCodeFuel_replicate_five_false (fuel : Nat) (h : 1 ≤ fuel) :
    decodeCodeFuel fuel (List.replicate 5 false) = some [.pushNat 0] := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  show decodeCodeFuel (f + 1) [false, false, false, false, false]
      = some [.pushNat 0]
  cases f with
  | zero => simp [decodeCodeFuel, decodeInstr, decodeNat]
  | succ f => simp [decodeCodeFuel, decodeInstr, decodeNat]

/-- Appending replicates (proved here: no `List.replicate_add` in
    this toolchain's core library). -/
theorem replicate_add' (m n : Nat) (a : Bool) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show m + 1 + n = (m + n) + 1 by omega, List.replicate_succ, ih,
        List.replicate_succ, List.cons_append]

/-- 6..9 zero bits alone are a decode error (one phantom, then a
    1..4-bit fragment). -/
theorem decodeCodeFuel_replicate_false_6to9 (fuel : Nat) (k : Nat)
    (h1 : 6 ≤ k) (h2 : k ≤ 9) :
    decodeCodeFuel fuel (List.replicate k false) = none := by
  cases fuel with
  | zero =>
      cases h : List.replicate k false with
      | nil =>
          have hlen : (List.replicate k false).length = k := by simp
          rw [h] at hlen
          simp at hlen
          omega
      | cons b bs => rfl
  | succ fuel =>
      have hsplit : List.replicate k false
          = List.replicate 5 false ++ List.replicate (k - 5) false := by
        have h := replicate_add' 5 (k - 5) false
        rw [show 5 + (k - 5) = k by omega] at h
        exact h
      have hstep : decodeCodeFuel (fuel + 1) (List.replicate k false)
          = (decodeCodeFuel fuel (List.replicate (k - 5) false)).map
              (.pushNat 0 :: ·) := by
        rw [hsplit]
        simp [decodeCodeFuel, decodeInstr, decodeNat]
      simp [hstep, decodeCodeFuel_replicate_false_le4 fuel (k - 5) (by omega) (by omega)]

/-- Exactly 10 zero bits alone decode as two `.pushNat 0`. -/
theorem decodeCodeFuel_replicate_ten_false (fuel : Nat) (h : 2 ≤ fuel) :
    decodeCodeFuel fuel (List.replicate 10 false)
      = some [.pushNat 0, .pushNat 0] := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  show decodeCodeFuel (f + 2)
      [false, false, false, false, false, false, false, false, false, false]
      = some [.pushNat 0, .pushNat 0]
  have hstep : decodeCodeFuel (f + 2)
        [false, false, false, false, false, false, false, false, false, false]
      = (decodeCodeFuel (f + 1) (List.replicate 5 false)).map
          (.pushNat 0 :: ·) := by
    simp [decodeCodeFuel, decodeInstr, decodeNat]
  rw [hstep]
  show Option.map (fun x => Instr.pushNat 0 :: x)
      (decodeCodeFuel (f + 1) (List.replicate 5 false))
      = some [.pushNat 0, .pushNat 0]
  simp only [decodeCodeFuel_replicate_five_false (f + 1) (by omega),
    Option.map_some]

/-! ## The window, for every program -/

/-- Fuel lemma: 1..4 trailing zero bits are a decode error, for any
    program and any fuel that covers the program. -/
theorem decodeCodeFuel_encodeCode_replicate_false_le4 :
    ∀ (code : List Instr) (fuel : Nat) (k : Nat), 1 ≤ k → k ≤ 4 →
      code.length ≤ fuel →
      decodeCodeFuel fuel (encodeCode code ++ List.replicate k false) = none := by
  intro code
  induction code with
  | nil =>
      intro fuel k h1 h2 _
      show decodeCodeFuel fuel (List.replicate k false) = none
      exact decodeCodeFuel_replicate_false_le4 fuel k h1 h2
  | cons i code ih =>
      intro fuel k h1 h2 hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hlen : code.length ≤ fuel := by
            simp only [List.length_cons] at hfuel; omega
          have hne : encodeInstr i ++
              (encodeCode code ++ List.replicate k false) ≠ [] := by
            cases i <;> simp [encodeInstr]
          have happ : encodeCode (i :: code) ++ List.replicate k false
              = encodeInstr i ++ (encodeCode code ++ List.replicate k false) := by
            simp [encodeCode, List.append_assoc]
          rw [happ]
          show decodeCodeFuel (fuel + 1)
              (encodeInstr i ++ (encodeCode code ++ List.replicate k false)) = none
          cases hbits : encodeInstr i ++
              (encodeCode code ++ List.replicate k false) with
          | nil => exact absurd hbits hne
          | cons b bs =>
              show (match decodeInstr (b :: bs) with
                    | some (j, rest) => (decodeCodeFuel fuel rest).map (j :: ·)
                    | none => none) = none
              rw [← hbits, decodeInstr_encodeInstr_append]
              simp [ih fuel k h1 h2 hlen]

/-- Fuel lemma: exactly 5 trailing zero bits append one `.pushNat 0`,
    for any program and any fuel covering program + 1. -/
theorem decodeCodeFuel_encodeCode_replicate_five_false :
    ∀ (code : List Instr) (fuel : Nat), code.length + 1 ≤ fuel →
      decodeCodeFuel fuel (encodeCode code ++ List.replicate 5 false)
        = some (code ++ [.pushNat 0]) := by
  intro code
  induction code with
  | nil =>
      intro fuel hfuel
      show decodeCodeFuel fuel (List.replicate 5 false) = some [.pushNat 0]
      exact decodeCodeFuel_replicate_five_false fuel (by simpa using hfuel)
  | cons i code ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hlen : code.length + 1 ≤ fuel := by
            simp only [List.length_cons] at hfuel; omega
          have hne : encodeInstr i ++
              (encodeCode code ++ List.replicate 5 false) ≠ [] := by
            cases i <;> simp [encodeInstr]
          have happ : encodeCode (i :: code) ++ List.replicate 5 false
              = encodeInstr i ++ (encodeCode code ++ List.replicate 5 false) := by
            simp [encodeCode, List.append_assoc]
          rw [happ]
          show decodeCodeFuel (fuel + 1)
              (encodeInstr i ++ (encodeCode code ++ List.replicate 5 false)) = _
          cases hbits : encodeInstr i ++
              (encodeCode code ++ List.replicate 5 false) with
          | nil => exact absurd hbits hne
          | cons b bs =>
              show (match decodeInstr (b :: bs) with
                    | some (j, rest) => (decodeCodeFuel fuel rest).map (j :: ·)
                    | none => none) = _
              rw [← hbits, decodeInstr_encodeInstr_append]
              simp only [ih fuel hlen, Option.map_some, List.cons_append]

/-- Fuel lemma: 6..9 trailing zero bits are a decode error (one
    phantom, then a 1..4-bit fragment), for any program. -/
theorem decodeCodeFuel_encodeCode_replicate_false_6to9 :
    ∀ (code : List Instr) (fuel : Nat) (k : Nat), 6 ≤ k → k ≤ 9 →
      code.length + 1 ≤ fuel →
      decodeCodeFuel fuel (encodeCode code ++ List.replicate k false) = none := by
  intro code
  induction code with
  | nil =>
      intro fuel k h1 h2 _
      show decodeCodeFuel fuel (List.replicate k false) = none
      exact decodeCodeFuel_replicate_false_6to9 fuel k h1 h2
  | cons i code ih =>
      intro fuel k h1 h2 hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hlen : code.length + 1 ≤ fuel := by
            simp only [List.length_cons] at hfuel; omega
          have hne : encodeInstr i ++
              (encodeCode code ++ List.replicate k false) ≠ [] := by
            cases i <;> simp [encodeInstr]
          have happ : encodeCode (i :: code) ++ List.replicate k false
              = encodeInstr i ++ (encodeCode code ++ List.replicate k false) := by
            simp [encodeCode, List.append_assoc]
          rw [happ]
          show decodeCodeFuel (fuel + 1)
              (encodeInstr i ++ (encodeCode code ++ List.replicate k false)) = none
          cases hbits : encodeInstr i ++
              (encodeCode code ++ List.replicate k false) with
          | nil => exact absurd hbits hne
          | cons b bs =>
              show (match decodeInstr (b :: bs) with
                    | some (j, rest) => (decodeCodeFuel fuel rest).map (j :: ·)
                    | none => none) = none
              rw [← hbits, decodeInstr_encodeInstr_append]
              simp [ih fuel k h1 h2 hlen]

/-- Fuel lemma: exactly 10 trailing zero bits append two
    `.pushNat 0` instructions, for any program. -/
theorem decodeCodeFuel_encodeCode_replicate_ten_false :
    ∀ (code : List Instr) (fuel : Nat), code.length + 2 ≤ fuel →
      decodeCodeFuel fuel (encodeCode code ++ List.replicate 10 false)
        = some (code ++ [.pushNat 0, .pushNat 0]) := by
  intro code
  induction code with
  | nil =>
      intro fuel hfuel
      show decodeCodeFuel fuel (List.replicate 10 false)
        = some [.pushNat 0, .pushNat 0]
      exact decodeCodeFuel_replicate_ten_false fuel (by simpa using hfuel)
  | cons i code ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hlen : code.length + 2 ≤ fuel := by
            simp only [List.length_cons] at hfuel; omega
          have hne : encodeInstr i ++
              (encodeCode code ++ List.replicate 10 false) ≠ [] := by
            cases i <;> simp [encodeInstr]
          have happ : encodeCode (i :: code) ++ List.replicate 10 false
              = encodeInstr i ++ (encodeCode code ++ List.replicate 10 false) := by
            simp [encodeCode, List.append_assoc]
          rw [happ]
          show decodeCodeFuel (fuel + 1)
              (encodeInstr i ++ (encodeCode code ++ List.replicate 10 false)) = _
          cases hbits : encodeInstr i ++
              (encodeCode code ++ List.replicate 10 false) with
          | nil => exact absurd hbits hne
          | cons b bs =>
              show (match decodeInstr (b :: bs) with
                    | some (j, rest) => (decodeCodeFuel fuel rest).map (j :: ·)
                    | none => none) = _
              rw [← hbits, decodeInstr_encodeInstr_append]
              simp only [ih fuel hlen, Option.map_some, List.cons_append]

/-- 1..4 trailing zero bits are always a decode error. -/
theorem decodeCode_trailing_zeros_lt5_none (code : List Instr) (k : Nat)
    (h1 : 1 ≤ k) (h2 : k ≤ 4) :
    decodeCode (encodeCode code ++ List.replicate k false) = none := by
  show decodeCodeFuel
      (encodeCode code ++ List.replicate k false).length
      (encodeCode code ++ List.replicate k false) = none
  apply decodeCodeFuel_encodeCode_replicate_false_le4
  · exact h1
  · exact h2
  · have h := encodeCode_length_ge code
    simp only [List.length_append, List.length_replicate]
    omega

/-- Exactly 5 trailing zero bits always append one `.pushNat 0`. -/
theorem decodeCode_trailing_5zeros_one_phantom (code : List Instr) :
    decodeCode (encodeCode code ++ List.replicate 5 false)
      = some (code ++ [.pushNat 0]) := by
  show decodeCodeFuel
      (encodeCode code ++ List.replicate 5 false).length
      (encodeCode code ++ List.replicate 5 false) = _
  apply decodeCodeFuel_encodeCode_replicate_five_false
  have h := encodeCode_length_ge code
  simp only [List.length_append, List.length_replicate]
  omega

/-- 6..9 trailing zero bits are always a decode error. -/
theorem decodeCode_trailing_zeros_6to9_none (code : List Instr) (k : Nat)
    (h1 : 6 ≤ k) (h2 : k ≤ 9) :
    decodeCode (encodeCode code ++ List.replicate k false) = none := by
  show decodeCodeFuel
      (encodeCode code ++ List.replicate k false).length
      (encodeCode code ++ List.replicate k false) = none
  apply decodeCodeFuel_encodeCode_replicate_false_6to9
  · exact h1
  · exact h2
  · have h := encodeCode_length_ge code
    simp only [List.length_append, List.length_replicate]
    omega

/-- Exactly 10 trailing zero bits always append two `.pushNat 0`. -/
theorem decodeCode_trailing_10zeros_two_phantoms (code : List Instr) :
    decodeCode (encodeCode code ++ List.replicate 10 false)
      = some (code ++ [.pushNat 0, .pushNat 0]) := by
  show decodeCodeFuel
      (encodeCode code ++ List.replicate 10 false).length
      (encodeCode code ++ List.replicate 10 false) = _
  apply decodeCodeFuel_encodeCode_replicate_ten_false
  have h := encodeCode_length_ge code
  simp only [List.length_append, List.length_replicate]
  omega

#print axioms decodeCode_trailing_zeros_lt5_none
#print axioms decodeCode_trailing_5zeros_one_phantom
#print axioms decodeCode_trailing_zeros_6to9_none
#print axioms decodeCode_trailing_10zeros_two_phantoms

end AxiomProofs.DecoderPaddingGeneral
