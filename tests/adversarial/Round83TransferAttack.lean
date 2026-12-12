import AxiomVM.Encoding
import AxiomVM.VM
import AxiomProofs.DecoderTailGeneral
import AxiomProofs.DecoderPhantomWindow
import AxiomProofs.WireBoundary

/-! Lane 3 round 83: transfer attack on lane 2 round 88
    (`tests/AstraDiffFive.lean`, commit `8dcfc75`).

    Round 82 left one open point: does the tests-side general proof
    of astra t29 seq29's "difference is only 5" transfer to the
    product prototype `decodeWire` (`proofs/AxiomProofs/WireBoundary.lean`),
    and is the `(3, 0)` notation (astra's `(3, 8)`) correct?

    Attack method: (1) re-run the lane-2 file at HEAD; (2) try to
    break the arithmetic skeleton, the bit lemma and the
    `decodeBounded` transfer by proving the two boundary functions
    extensionally equal — a disagreement anywhere would be the
    break; (3) re-prove the gap theorem directly over the product
    `decodeWire`, using only product definitions + the
    `WireBoundary` extraction lemmas + lane 1's decoder theorems,
    so the transfer does not rest on the tests-side copy at all;
    (4) pin the (3, 0) pair against the product prototype.

    Result: NOT BROKEN — the transfer holds, proved generally.
    `decodeBounded` (tests-side copy) is extensionally equal to
    product `decodeWire` (`decodeBounded_eq_decodeWire`, general,
    no `decide` sweep); the only structural difference is
    `decodeBounded`'s extra full-consumption check, which is
    redundant because product `decodeCode` consumes exactly
    (`encodeCode_decodeCode`). The gap theorem is re-proved over
    `decodeWire` (`wireGap_five`), so astra's "difference is only
    5" now stands on the product prototype itself, not on the
    tests-side copy. The `(3, 0)` notation is correct: the mini
    pair (11, 16) reads the final byte at 3 and at 8 bits
    (`n2 % 8 = 0`), pinned against the product here
    (`wireGap_mini`).

    The replayed lemmas in §3 are verbatim from
    `tests/AstraDiffFive.lean` (same proofs, relabelled as replay);
    the definitions in §0 are verbatim from the same file
    (extracted by script, diff-verified). The equivalence in §1
    and the wire-level theorem in §4 are new.

    Scope: host-side Lean checks only (Lean 4.36.0). Comparison
    model only; no `src/` change, no decoder change, no verifier
    or trust-boundary change. The closure decision for the
    "difference is only 5" item stays astra's and Ren's. -/

open AxiomLang AxiomVM

/-! ## §0 Verbatim copies from `tests/AstraDiffFive.lean` (lane 2 round 88).
    These are the definitions under attack; the transfer proof in §1
    is about exactly these definitions, not a paraphrase. -/

/-- One byte to its 8 MSB-first bits. -/
def byteToBits (b : Nat) : List Bool :=
  (List.range 8).map fun i => (b / 2 ^ (7 - i)) % 2 = 1

/-- Unpack bytes to a bitstream (MSB-first). -/
def unpackBytes (bytes : List Nat) : List Bool :=
  bytes.flatMap byteToBits

/-- Boundary unpack: exactly `⌈n/8⌉` bytes, all bytes < 256,
    trailing unused bits (positions `n .. 8*len-1`) all zero,
    else `none`. Returns the first `n` bits. -/
def unpackFirstN (bytes : List Nat) (n : Nat) : Option (List Bool) :=
  if bytes.length != (n + 7) / 8 then none
  else if !(bytes.all (· < 256)) then none
  else
    let bits := unpackBytes bytes
    if (bits.drop n).all (· == false) then some (bits.take n) else none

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

/-- A (7 ones), left-nested: 13 instructions, 73 bits, value 7. -/
def codeA73 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- The shared 10 bytes: hex `14290520a41482905200`, exactly
    astra t29 seq24's string. -/
def aBytes : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]

/-- D's 6 bytes, MSB-first, from the product encoding. -/
def dBytes : List Nat := [20, 44, 130, 225, 121, 16]

/-- The repacked-42 program: D's first 6 instructions (the last
    `add` is missing). -/
def prefix42 : List Instr :=
  [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add]

/-! ## §1 Transfer: the tests-side boundary function IS the product prototype -/

/-- The tests-side byte unpacking is the product's `byteBits`
    (`Nat.testBit_eq_decide_div_mod_eq`, Init). -/
theorem byteToBits_eq_byteBits (b : Nat) : byteToBits b =
    AxiomProofs.WireBoundary.byteBits b := by
  unfold byteToBits AxiomProofs.WireBoundary.byteBits
  rw [List.map_eq_map_iff]
  intro i _
  exact (Nat.testBit_eq_decide_div_mod_eq (x := b) (i := 7 - i)).symm

/-- The tests-side bitstream is the product's `wireBits`. -/
theorem unpackBytes_eq_wireBits (bs : List Nat) :
    unpackBytes bs = AxiomProofs.WireBoundary.wireBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      show byteToBits b ++ unpackBytes bs =
        AxiomProofs.WireBoundary.byteBits b ++ AxiomProofs.WireBoundary.wireBits bs
      rw [byteToBits_eq_byteBits, ih]

/-- If all three guards pass, the tests-side unpack succeeds with
    the first `n` bits. -/
theorem unpackFirstN_some_of {bs : List Nat} {n : Nat}
    (hlen : bs.length = (n + 7) / 8) (hrange : bs.all (· < 256))
    (hz : ((unpackBytes bs).drop n).all (· == false)) :
    unpackFirstN bs n = some ((unpackBytes bs).take n) := by
  unfold unpackFirstN
  have hne1 : ¬ ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
  have hne2 : ¬ ((!bs.all (· < 256)) = true) := by simp [hrange]
  rw [ite_eq_right hne1, ite_eq_right hne2]
  dsimp only
  rw [ite_eq_left hz]

/-- If any guard fails, the tests-side unpack fails. -/
theorem unpackFirstN_none_of_not {bs : List Nat} {n : Nat}
    (h : ¬ (bs.length = (n + 7) / 8 ∧ bs.all (· < 256) ∧
      ((unpackBytes bs).drop n).all (· == false))) :
    unpackFirstN bs n = none := by
  unfold unpackFirstN
  by_cases hlen : bs.length = (n + 7) / 8
  · by_cases hrange : bs.all (· < 256)
    · by_cases hz : ((unpackBytes bs).drop n).all (· == false)
      · exact absurd ⟨hlen, hrange, hz⟩ h
      · have hne1 : ¬ ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
        have hne2 : ¬ ((!bs.all (· < 256)) = true) := by simp [hrange]
        rw [ite_eq_right hne1, ite_eq_right hne2]
        dsimp only
        rw [ite_eq_right hz]
    · have hne1 : ¬ ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
      have hpos : ((!bs.all (· < 256)) = true) := by simp [hrange]
      rw [ite_eq_right hne1, ite_eq_left hpos]
  · have hpos : ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
    rw [ite_eq_left hpos]

/-- If any guard fails, the product prototype fails. -/
theorem decodeWire_none_of_not {bs : List Nat} {n : Nat}
    (h : ¬ (bs.length = (n + 7) / 8 ∧ bs.all (· < 256) ∧
      ((AxiomProofs.WireBoundary.wireBits bs).drop n).all (· == false))) :
    AxiomProofs.WireBoundary.decodeWire n bs = none := by
  unfold AxiomProofs.WireBoundary.decodeWire
  by_cases hlen : bs.length = (n + 7) / 8
  · by_cases hrange : bs.all (· < 256)
    · by_cases hz : ((AxiomProofs.WireBoundary.wireBits bs).drop n).all (· == false)
      · exact absurd ⟨hlen, hrange, hz⟩ h
      · have hne1 : ¬ ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
        have hne2 : ¬ ((!bs.all (· < 256)) = true) := by simp [hrange]
        have hx : ((AxiomProofs.WireBoundary.wireBits bs).drop n).all
            (· == false) = false := by
          cases hX : ((AxiomProofs.WireBoundary.wireBits bs).drop n).all
              (· == false) with
          | true => exact absurd hX hz
          | false => rfl
        have hpos : ((!((AxiomProofs.WireBoundary.wireBits bs).drop n).all
            (· == false)) = true) := by
          rw [hx]
          exact Bool.not_false
        rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_left hpos]
    · have hne1 : ¬ ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
      have hpos : ((!bs.all (· < 256)) = true) := by simp [hrange]
      rw [ite_eq_right hne1, ite_eq_left hpos]
  · have hpos : ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
    rw [ite_eq_left hpos]

/-- If all three guards pass, the product prototype is just the
    product decoder on the first `n` bits. -/
theorem decodeWire_some_reduce {bs : List Nat} {n : Nat}
    (hlen : bs.length = (n + 7) / 8) (hrange : bs.all (· < 256))
    (hz : ((AxiomProofs.WireBoundary.wireBits bs).drop n).all (· == false)) :
    AxiomProofs.WireBoundary.decodeWire n bs =
      decodeCode ((AxiomProofs.WireBoundary.wireBits bs).take n) := by
  unfold AxiomProofs.WireBoundary.decodeWire
  have hne1 : ¬ ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
  have hne2 : ¬ ((!bs.all (· < 256)) = true) := by simp [hrange]
  have hne3 : ¬ ((!((AxiomProofs.WireBoundary.wireBits bs).drop n).all
      (· == false)) = true) := by
    intro hcon
    rw [hz] at hcon
    exact Bool.noConfusion hcon
  rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3]

/-- Unpacking bytes gives 8 bits per byte. -/
theorem unpackBytes_length (bs : List Nat) :
    (unpackBytes bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have hb : (byteToBits b).length = 8 := by simp [byteToBits]
      calc (unpackBytes (b :: bs)).length
          = (byteToBits b).length + (unpackBytes bs).length := by
            simp [unpackBytes, List.length_append]
        _ = 8 + 8 * bs.length := by rw [hb, ih]
        _ = 8 * (b :: bs).length := by
            simp only [List.length_cons]
            omega

/-- TRANSFER (general): the tests-side boundary function and the
    product prototype agree on every byte list and every length.
    The only structural difference is `decodeBounded`'s extra
    full-consumption check, which is redundant: product
    `decodeCode` consumes exactly (`encodeCode_decodeCode`), so a
    successful decode always re-encodes to exactly `n` bits. -/
theorem decodeBounded_eq_decodeWire (bs : List Nat) (n : Nat) :
    decodeBounded bs n = AxiomProofs.WireBoundary.decodeWire n bs := by
  have hw : AxiomProofs.WireBoundary.wireBits bs = unpackBytes bs :=
    (unpackBytes_eq_wireBits bs).symm
  by_cases h : bs.length = (n + 7) / 8 ∧ bs.all (· < 256) ∧
      ((unpackBytes bs).drop n).all (· == false)
  · obtain ⟨hlen, hrange, hz⟩ := h
    have hz' : ((AxiomProofs.WireBoundary.wireBits bs).drop n).all (· == false) := by
      rw [hw]; exact hz
    have hu : unpackFirstN bs n = some ((unpackBytes bs).take n) :=
      unpackFirstN_some_of hlen hrange hz
    have hdw : AxiomProofs.WireBoundary.decodeWire n bs =
        decodeCode ((AxiomProofs.WireBoundary.wireBits bs).take n) :=
      decodeWire_some_reduce hlen hrange hz'
    rw [hdw, hw]
    unfold decodeBounded
    rw [hu]
    dsimp only
    cases hd : decodeCode ((unpackBytes bs).take n) with
    | none => rfl
    | some code =>
        have hcan : encodeCode code = (unpackBytes bs).take n :=
          encodeCode_decodeCode hd
        have hlen2 : ((unpackBytes bs).take n).length = n := by
          rw [List.length_take]
          have hle : n ≤ (unpackBytes bs).length := by
            rw [unpackBytes_length]
            omega
          omega
        dsimp only
        rw [ite_eq_left (by rw [hcan]; exact hlen2)]
  · have hdb : decodeBounded bs n = none := by
      unfold decodeBounded
      rw [unpackFirstN_none_of_not h]
    have hdw : AxiomProofs.WireBoundary.decodeWire n bs = none := by
      apply decodeWire_none_of_not
      intro ⟨hlen, hrange, hz'⟩
      exact h ⟨hlen, hrange, by rw [hw] at hz'; exact hz'⟩
    rw [hdb, hdw]


/-! ## §3 Replay: the bit-level chain from `tests/AstraDiffFive.lean`.
    Verbatim proofs, relabelled as replay — re-checking lane 2's
    argument step by step rather than citing it. -/

/-- Same byte count (`⌈n/8⌉` equal) forces the lengths within 7
    of each other. Pure arithmetic over the byte-count rule. -/
theorem sameByte_diff_le_seven {n1 n2 : Nat}
    (h : (n1 + 7) / 8 = (n2 + 7) / 8) : n2 ≤ n1 + 7 := by omega

/-- A difference of 5 inside one byte forces astra's three
    final-byte usage candidates: the shorter length uses 1, 2 or
    3 bits of its last byte and the longer uses 6, 7 or 8. The
    third pair is written `(3, 0)` (`n2 % 8 = 0` is the 8th bit
    used, astra's `(3, 8)`). -/
theorem diff_five_candidates {n1 n2 : Nat} (h : n2 = n1 + 5)
    (hB : (n1 + 7) / 8 = (n2 + 7) / 8) :
    (n1 % 8 = 1 ∧ n2 % 8 = 6) ∨
    (n1 % 8 = 2 ∧ n2 % 8 = 7) ∨
    (n1 % 8 = 3 ∧ n2 % 8 = 0) := by omega


/-- Taking a prefix of an all-false list stays all-false. -/
theorem all_false_take {l : List Bool} {d : Nat}
    (h : l.all (· == false)) : (l.take d).all (· == false) := by
  rw [List.all_eq_true] at h ⊢
  intro x hx
  exact h x (List.mem_of_mem_take hx)

/-- An all-false list is the replicate of its length. -/
theorem all_false_eq_replicate {l : List Bool}
    (h : l.all (· == false)) : l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      cases b with
      | false =>
          have hl : l.all (· == false) := by
            simpa using h
          rw [ih hl]
          simp only [List.length_cons, List.replicate_succ,
            List.length_replicate]
      | true =>
          exfalso
          simp at h

/-- If an all-false tail decodes at all, its length is a multiple
    of 5. Via lane 1's general trailing-zero characterisation
    (`decodeCode_trailing_zeros`, empty program). -/
theorem decodeCode_replicate_false_some {d : Nat} {c : List Instr}
    (h : decodeCode (List.replicate d false) = some c) :
    d % 5 = 0 := by
  by_cases hne : d % 5 = 0
  · exact hne
  · exfalso
    have hz :=
      AxiomProofs.DecoderPhantomWindow.decodeCode_trailing_zeros [] d
    simp only [encodeCode, List.flatMap_nil, List.nil_append] at hz
    rw [ite_eq_right hne] at hz
    rw [h] at hz
    simp at hz

/-- Bit-level form: the longer bitstring is the shorter one plus
    an all-false tail, both decode with full consumption, and
    both share one byte count. Then the gap is exactly 5. -/
theorem bothDecodable_diff_five_bits {n1 n2 : Nat}
    {p1 p2 : List Instr} {bits1 bits2 : List Bool}
    (hbits : bits2 = bits1 ++ List.replicate (n2 - n1) false)
    (hd1 : decodeCode bits1 = some p1)
    (hd2 : decodeCode bits2 = some p2)
    (_hlen1 : (encodeCode p1).length = n1)
    (_hlen2 : (encodeCode p2).length = n2)
    (hB : (n1 + 7) / 8 = (n2 + 7) / 8) (hlt : n1 < n2) :
    n2 - n1 = 5 := by
  have hdle : n2 - n1 ≤ 7 := by omega
  have hcan1 : encodeCode p1 = bits1 := encodeCode_decodeCode hd1
  have hcan2 : encodeCode p2 = bits2 := encodeCode_decodeCode hd2
  have happ : decodeCode (encodeCode p1 ++
      List.replicate (n2 - n1) false) = some p2 := by
    rw [hcan1, ← hbits]
    exact hd2
  rw [AxiomProofs.DecoderTailGeneral.decodeCode_append] at happ
  obtain ⟨suf, hsuf, hp2⟩ :
      ∃ suf, decodeCode (List.replicate (n2 - n1) false) = some suf ∧
        p1 ++ suf = p2 := by
    cases htail : decodeCode (List.replicate (n2 - n1) false) with
    | none => simp [htail] at happ
    | some suf =>
        exact ⟨suf, rfl, by simpa [htail] using happ⟩
  have hmod : (n2 - n1) % 5 = 0 :=
    decodeCode_replicate_false_some hsuf
  omega

/-! ## §4 The gap theorem, proved directly over the product prototype -/

/-- The product bitstream has 8 bits per byte. -/
theorem wireBits_length (bs : List Nat) :
    (AxiomProofs.WireBoundary.wireBits bs).length = 8 * bs.length := by
  rw [← unpackBytes_eq_wireBits]
  exact unpackBytes_length bs

/-- TRANSFER COROLLARY: if the same byte list is accepted by the
    product prototype at two lengths `n1 < n2`, the gap is exactly
    5. Proved here from product definitions + the `WireBoundary`
    extraction lemmas + lane 1's decoder theorems; the tests-side
    copy is not used. -/
theorem wireGap_five {bs : List Nat} {n1 n2 : Nat} {p1 p2 : List Instr}
    (h1 : AxiomProofs.WireBoundary.decodeWire n1 bs = some p1)
    (h2 : AxiomProofs.WireBoundary.decodeWire n2 bs = some p2)
    (hlt : n1 < n2) :
    n2 - n1 = 5 := by
  have hb1 := AxiomProofs.WireBoundary.decodeWire_some_byteCount h1
  have hb2 := AxiomProofs.WireBoundary.decodeWire_some_byteCount h2
  have hz1 := AxiomProofs.WireBoundary.decodeWire_some_trailingZero h1
  have hd1 := AxiomProofs.WireBoundary.decodeWire_some_decodeCode h1
  have hd2 := AxiomProofs.WireBoundary.decodeWire_some_decodeCode h2
  have hB : (n1 + 7) / 8 = (n2 + 7) / 8 := by rw [← hb1, ← hb2]
  have hlen : (AxiomProofs.WireBoundary.wireBits bs).length = 8 * bs.length :=
    wireBits_length bs
  have hl1 : (encodeCode p1).length = n1 := by
    have hcan : encodeCode p1 = (AxiomProofs.WireBoundary.wireBits bs).take n1 :=
      encodeCode_decodeCode hd1
    rw [hcan, List.length_take]
    have hle : n1 ≤ (AxiomProofs.WireBoundary.wireBits bs).length := by
      rw [hlen]; omega
    omega
  have hl2 : (encodeCode p2).length = n2 := by
    have hcan : encodeCode p2 = (AxiomProofs.WireBoundary.wireBits bs).take n2 :=
      encodeCode_decodeCode hd2
    rw [hcan, List.length_take]
    have hle : n2 ≤ (AxiomProofs.WireBoundary.wireBits bs).length := by
      rw [hlen]; omega
    omega
  have hbits : (AxiomProofs.WireBoundary.wireBits bs).take n2 =
      (AxiomProofs.WireBoundary.wireBits bs).take n1 ++
        List.replicate (n2 - n1) false := by
    have hdrop : ((AxiomProofs.WireBoundary.wireBits bs).drop n1).take (n2 - n1) =
        List.replicate (n2 - n1) false := by
      have hall := all_false_take
        (l := (AxiomProofs.WireBoundary.wireBits bs).drop n1) (d := n2 - n1) hz1
      rw [all_false_eq_replicate hall]
      congr 1
      rw [List.length_take]
      have hge : n2 - n1 ≤
          ((AxiomProofs.WireBoundary.wireBits bs).drop n1).length := by
        rw [List.length_drop]
        omega
      omega
    have hsplit : (AxiomProofs.WireBoundary.wireBits bs).take n2 =
        (AxiomProofs.WireBoundary.wireBits bs).take n1 ++
          ((AxiomProofs.WireBoundary.wireBits bs).drop n1).take (n2 - n1) := by
      have h1 := (List.take_append_drop n1
        ((AxiomProofs.WireBoundary.wireBits bs).take n2)).symm
      rw [List.take_take] at h1
      have hmin : min n1 n2 = n1 := by omega
      rw [hmin, List.drop_take] at h1
      exact h1
    rw [hsplit, hdrop]
  exact bothDecodable_diff_five_bits hbits hd1 hd2 hl1 hl2 hB hlt

/-! ## §5 Product pins: the (3, 0) pair against the product prototype -/

/-- Mini (11, 16) through the PRODUCT prototype: difference 5,
    candidate pair (3, 0) — astra's (3, 8): the longer reading
    uses all 8 bits of its last byte (`16 % 8 = 0`). -/
theorem wireGap_mini :
    AxiomProofs.WireBoundary.decodeWire 11 [8, 0] =
      some [.pushNat 1, .pushNat 0] ∧
    AxiomProofs.WireBoundary.decodeWire 16 [8, 0] =
      some [.pushNat 1, .pushNat 0, .pushNat 0] ∧
    16 - 11 = 5 ∧ (11 % 8 = 3 ∧ 16 % 8 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Executable agreement on the headline pair: the tests-side
    copy and the product prototype give the same answer on A. -/
theorem wireGap_agree_A :
    decodeBounded aBytes 73 =
      AxiomProofs.WireBoundary.decodeWire 73 aBytes ∧
    decodeBounded aBytes 78 =
      AxiomProofs.WireBoundary.decodeWire 78 aBytes := by
  refine ⟨by decide, by decide⟩

/-- Summary: the gap is 5 over the product prototype, the three
    final-byte candidate pairs are forced by the arithmetic, and
    the (3, 0) pair is realised on the product. -/
theorem transferSummary83 :
    (∀ {bs : List Nat} {n1 n2 : Nat} {p1 p2 : List Instr},
      AxiomProofs.WireBoundary.decodeWire n1 bs = some p1 →
      AxiomProofs.WireBoundary.decodeWire n2 bs = some p2 →
      n1 < n2 → n2 - n1 = 5) ∧
    (∀ {n1 n2 : Nat}, n2 = n1 + 5 → (n1 + 7) / 8 = (n2 + 7) / 8 →
      (n1 % 8 = 1 ∧ n2 % 8 = 6) ∨
      (n1 % 8 = 2 ∧ n2 % 8 = 7) ∨
      (n1 % 8 = 3 ∧ n2 % 8 = 0)) ∧
    16 - 11 = 5 ∧ (11 % 8 = 3 ∧ 16 % 8 = 0) :=
  ⟨fun h1 h2 hlt => wireGap_five h1 h2 hlt,
    fun h hB => diff_five_candidates h hB,
    by decide, by decide⟩

#print axioms byteToBits_eq_byteBits
#print axioms unpackBytes_eq_wireBits
#print axioms unpackFirstN_some_of
#print axioms unpackFirstN_none_of_not
#print axioms decodeWire_none_of_not
#print axioms decodeWire_some_reduce
#print axioms decodeBounded_eq_decodeWire
#print axioms sameByte_diff_le_seven
#print axioms diff_five_candidates
#print axioms all_false_take
#print axioms all_false_eq_replicate
#print axioms decodeCode_replicate_false_some
#print axioms bothDecodable_diff_five_bits
#print axioms unpackBytes_length
#print axioms wireBits_length
#print axioms wireGap_five
#print axioms wireGap_mini
#print axioms wireGap_agree_A
#print axioms transferSummary83
