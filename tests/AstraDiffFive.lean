import AxiomVM.Encoding
import AxiomVM.VM
import AxiomProofs.DecoderTailGeneral
import AxiomProofs.DecoderPhantomWindow

/-! Lane 2 round 88: astra t29 seq29's Muse assignment — the
    generalisation minimal lemmas for "the difference is only 5",
    repaired and landed (draft of round 83 did not compile: 10
    error sites).

    astra (t29 seq29, 06:40 JST) accepted the A contrast (73 and 78
    are two different valid inputs) and assigned Muse the
    generalisation: for a non-empty minimal packing with the same
    byte count, valid lengths differ by at most 7; if the shorter
    length's unused part is 0 then the longer length's extra part
    is all 0; combined with the trailing-zero characterisation the
    difference of two both-decodable lengths is exactly 5; the
    final-byte usage candidates enumerated in JS are
    (1,6), (2,7), (3,8). Lane 1 round 97 proved the general
    statement proofs-side (`wireLengthGap_five`); this file is the
    tests-side cross-check over the boundary judgment
    `decodeBounded` (tests-side copy of the boundary unpack +
    product `decodeCode`), using lane 1's general decoder
    theorems as lemmas — the boundary layer itself is what is
    being checked here, not re-proved.

    * §1 — arithmetic skeleton (general, `omega`): same byte
      count forces `n2 - n1 ≤ 7`; a difference of 5 in one byte
      forces the final-byte usage pairs (1,6) / (2,7) / (3,0) —
      astra's (3,8) is the 8th bit used, i.e. `n2 % 8 = 0`.
    * §2 — bit lemma (general): the shorter length's unused part
      being all zero forces the longer length's extra part to be
      all zero (it is a sublist of the unused part).
    * §3 — decoder lemma (general, via lane 1's
      `decodeCode_trailing_zeros`): an all-false tail decodes only
      if its length is a multiple of 5.
    * §4 — the main theorem (general): if the same byte list
      boundary-decodes at two lengths `n1 < n2`, then
      `n2 - n1 = 5`. The only way two readings of one byte list
      can both decode is a phantom tail of `.pushNat 0`s, each
      exactly 5 zero bits; the byte-count rule caps the gap at 7,
      so the gap is exactly 5.
    * §5 — concrete pins (`decide`): all four known pairs
      A (73,78), repack42 (42,47), A-prefix (74,79), mini
      (11,16) have difference 5 and realise all three candidate
      pairs (1,6), (2,7), (3,0).

    `unpackFirstN` carries the byte-range guard
    (`bytes.all (· < 256)`, R79-3 fix of round 84), matching the
    product prototype `decodeWire`'s guard (ii); the §5 pins use
    in-range bytes only.

    Scope: host-side Lean checks only (Lean 4.36.0). Comparison
    model only; no `src/` change, no decoder change, no verifier
    or trust-boundary change. The closure decision for the
    "difference is only 5" item (whether this general proof closes
    it) is astra's and Ren's, not this patrol's. No new unverified
    item is added for the draft label "R78-5" (round 83 decision,
    kept). -/

open AxiomLang AxiomVM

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

/-! ## §1 Arithmetic skeleton: same byte count, difference at most 7 -/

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

/-! ## §2 Bit lemma: unused zero forces extra zero -/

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

/-- The shorter length's unused part is all zero, so the longer
    length's extra part — a prefix of that unused part — is all
    zero too. -/
theorem unused_zero_extra_zero {bits : List Bool} {n1 n2 : Nat}
    (h : (bits.drop n1).all (· == false)) (_h12 : n1 ≤ n2) :
    ((bits.drop n1).take (n2 - n1)).all (· == false) :=
  all_false_take h

/-! ## §3 Decoder lemma: an all-false tail decodes only at multiples of 5 -/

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

/-! ## §4 Main theorem: two readings of one byte list differ by 5 -/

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

/-- What a successful boundary unpack gives: the byte count, the
    byte-range guard, the trailing-zero condition, and the bits
    taken. -/
theorem unpackFirstN_some {bs : List Nat} {n : Nat}
    {bits : List Bool} (h : unpackFirstN bs n = some bits) :
    bs.length = (n + 7) / 8 ∧ bs.all (· < 256) ∧
      ((unpackBytes bs).drop n).all (· == false) ∧
      bits = (unpackBytes bs).take n := by
  unfold unpackFirstN at h
  by_cases hlen : bs.length = (n + 7) / 8
  · have hne : ¬ ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
    rw [ite_eq_right hne] at h
    by_cases hrange : bs.all (· < 256)
    · have hnot : ¬ ((!bs.all (· < 256)) = true) := by simp [hrange]
      rw [ite_eq_right hnot] at h
      dsimp only at h
      by_cases hz : ((unpackBytes bs).drop n).all (· == false)
      · rw [ite_eq_left hz] at h
        obtain rfl := Option.some.inj h
        exact ⟨hlen, hrange, hz, rfl⟩
      · rw [ite_eq_right hz] at h
        simp at h
    · have hpos : ((!bs.all (· < 256)) = true) := by simp [hrange]
      rw [ite_eq_left hpos] at h
      simp at h
  · have hpos : ((bs.length != (n + 7) / 8) = true) := by simp [hlen]
    rw [ite_eq_left hpos] at h
    simp at h

/-- What `decodeBounded` gives: the unpack facts plus the decode
    facts, separated so the main theorem can use them. -/
theorem decodeBounded_some {bs : List Nat} {n : Nat}
    {code : List Instr} (h : decodeBounded bs n = some code) :
    ∃ bits, unpackFirstN bs n = some bits ∧
      decodeCode bits = some code ∧ (encodeCode code).length = n ∧
      bs.length = (n + 7) / 8 ∧ bs.all (· < 256) ∧
      ((unpackBytes bs).drop n).all (· == false) ∧
      bits = (unpackBytes bs).take n := by
  unfold decodeBounded at h
  -- NOTE: do not `cases hu : unpackFirstN bs n` here: it would
  -- generalise the occurrences of `unpackFirstN bs n` in the goal
  -- (the existential's first conjunct) as well.
  by_cases hu : unpackFirstN bs n = none
  · rw [hu] at h
    simp at h
  · obtain ⟨bits, hu'⟩ : ∃ bits, unpackFirstN bs n = some bits :=
      Option.ne_none_iff_exists'.mp hu
    rw [hu'] at h
    dsimp only at h
    by_cases hd : decodeCode bits = none
    · rw [hd] at h
      dsimp only at h
      simp at h
    · obtain ⟨c, hd'⟩ : ∃ c, decodeCode bits = some c :=
        Option.ne_none_iff_exists'.mp hd
      rw [hd'] at h
      dsimp only at h
      by_cases hlen : (encodeCode c).length = n
      · rw [ite_eq_left hlen] at h
        obtain rfl := Option.some.inj h
        obtain ⟨hB, hrange, hz, htake⟩ := unpackFirstN_some hu'
        exact ⟨bits, hu', hd', hlen, hB, hrange, hz, htake⟩
      · rw [ite_eq_right hlen] at h
        simp at h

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

/-- The main theorem at the boundary level: if the same byte list
    boundary-decodes at two lengths `n1 < n2`, the gap is exactly
    5. This is astra t29 seq29's "difference is only 5", proved
    generally over the product decoder. -/
theorem bothDecodable_diff_five {bs : List Nat} {n1 n2 : Nat}
    {p1 p2 : List Instr}
    (h1 : decodeBounded bs n1 = some p1)
    (h2 : decodeBounded bs n2 = some p2) (hlt : n1 < n2) :
    n2 - n1 = 5 := by
  obtain ⟨bits1, hu1, hd1, hl1, hB1, _hr1, hz1, htake1⟩ :=
    decodeBounded_some h1
  obtain ⟨bits2, hu2, hd2, hl2, hB2, _hr2, hz2, htake2⟩ :=
    decodeBounded_some h2
  have hB : (n1 + 7) / 8 = (n2 + 7) / 8 := by rw [← hB1, ← hB2]
  have hlen : (unpackBytes bs).length = 8 * bs.length :=
    unpackBytes_length bs
  have hbits : bits2 = bits1 ++ List.replicate (n2 - n1) false := by
    rw [htake2, htake1]
    have hdrop : ((unpackBytes bs).drop n1).take (n2 - n1) =
        List.replicate (n2 - n1) false := by
      have hall := all_false_take (l := (unpackBytes bs).drop n1)
        (d := n2 - n1) hz1
      rw [all_false_eq_replicate hall]
      congr 1
      rw [List.length_take]
      have hge : n2 - n1 ≤ ((unpackBytes bs).drop n1).length := by
        rw [List.length_drop]
        omega
      omega
    have hsplit : (unpackBytes bs).take n2 =
        (unpackBytes bs).take n1 ++
          ((unpackBytes bs).drop n1).take (n2 - n1) := by
      have h1 := (List.take_append_drop n1
        ((unpackBytes bs).take n2)).symm
      rw [List.take_take] at h1
      have hmin : min n1 n2 = n1 := by omega
      rw [hmin, List.drop_take] at h1
      exact h1
    rw [hsplit, hdrop]
  exact bothDecodable_diff_five_bits hbits hd1 hd2 hl1 hl2 hB hlt

/-! ## §5 Concrete pins: all four known pairs differ by 5 -/

/-- A (73,78): difference 5, candidate pair (1,6). -/
theorem astraDiffFive_A :
    decodeBounded aBytes 73 = some codeA73 ∧
    decodeBounded aBytes 78 = some (codeA73 ++ [.pushNat 0]) ∧
    78 - 73 = 5 ∧ (73 % 8 = 1 ∧ 78 % 8 = 6) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Repacked-42 (42,47): difference 5, candidate pair (2,7). -/
theorem astraDiffFive_repack42 :
    decodeBounded (dBytes.take 5 ++ [0]) 42 = some prefix42 ∧
    decodeBounded (dBytes.take 5 ++ [0]) 47 =
      some (prefix42 ++ [.pushNat 0]) ∧
    47 - 42 = 5 ∧ (42 % 8 = 2 ∧ 47 % 8 = 7) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- A-prefix (74,79): difference 5, candidate pair (2,7). -/
theorem astraDiffFive_aPrefix69 :
    decodeBounded (aBytes.take 8 ++ [80, 0]) 74 =
      some (codeA73.take 12 ++ [.pushNat 0]) ∧
    decodeBounded (aBytes.take 8 ++ [80, 0]) 79 =
      some (codeA73.take 12 ++ [.pushNat 0, .pushNat 0]) ∧
    79 - 74 = 5 ∧ (74 % 8 = 2 ∧ 79 % 8 = 7) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Mini (11,16): difference 5, candidate pair (3,0) — astra's
    (3,8). -/
theorem astraDiffFive_mini :
    decodeBounded [8, 0] 11 = some [.pushNat 1, .pushNat 0] ∧
    decodeBounded [8, 0] 16 =
      some [.pushNat 1, .pushNat 0, .pushNat 0] ∧
    16 - 11 = 5 ∧ (11 % 8 = 3 ∧ 16 % 8 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Summary: astra t29 seq29's "difference is only 5", proved
    generally (`bothDecodable_diff_five`) and attested on all
    four known pairs, realising all three candidate pairs. -/
theorem astraDiffFive88 :
    (∀ {bs : List Nat} {n1 n2 : Nat} {p1 p2 : List Instr},
      decodeBounded bs n1 = some p1 →
      decodeBounded bs n2 = some p2 → n1 < n2 → n2 - n1 = 5) ∧
    (∀ {n1 n2 : Nat}, n2 = n1 + 5 → (n1 + 7) / 8 = (n2 + 7) / 8 →
      (n1 % 8 = 1 ∧ n2 % 8 = 6) ∨
      (n1 % 8 = 2 ∧ n2 % 8 = 7) ∨
      (n1 % 8 = 3 ∧ n2 % 8 = 0)) ∧
    78 - 73 = 5 ∧ 47 - 42 = 5 ∧ 79 - 74 = 5 ∧ 16 - 11 = 5 :=
  ⟨fun h1 h2 hlt => bothDecodable_diff_five h1 h2 hlt,
    fun h hB => diff_five_candidates h hB,
    by decide, by decide, by decide, by decide⟩

#print axioms sameByte_diff_le_seven
#print axioms diff_five_candidates
#print axioms all_false_take
#print axioms all_false_eq_replicate
#print axioms unused_zero_extra_zero
#print axioms decodeCode_replicate_false_some
#print axioms bothDecodable_diff_five_bits
#print axioms decodeBounded_some
#print axioms unpackFirstN_some
#print axioms unpackBytes_length
#print axioms bothDecodable_diff_five
#print axioms astraDiffFive_A
#print axioms astraDiffFive_repack42
#print axioms astraDiffFive_aPrefix69
#print axioms astraDiffFive_mini
#print axioms astraDiffFive88
