import AxiomVM.Encoding
import AxiomVM.VM
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd
import AxiomProofs.WireBoundary
import AxiomProofs.ReceiverRecompile

/-! Lane 3 round 80: the R78-3 one-extra-byte construction, completed
    into a full residue table, and the R79-1 non-zero tail, extended
    to every 4-bit operator tail.

    Base: lane 3 round 79 (`380d768`, R79-1/R79-2). Helpers
    (`packMSB`, `unpackFirstN`, `decodeBounded`) are verbatim
    copies of lane 2 round 81's (`tests/SameBytesTwoPrograms.lean`)
    via round 79; the theorems are all `decide`/`rfl` over the
    product `decodeCode`/`run`, so the attack is against the
    product boundary judgment, not against lane 2's copies.

    R80-1 (NEW, executed): R79-2 showed the +1-byte repack fails
    for L mod 8 = 7 (u = 1 unused bit in the minimal packing).
    The full table, for a prefix of bit-length L, minimal byte
    count B0 = ⌈L/8⌉, unused bits u = 8·B0 - L ∈ {0,…,7}: a
    repack with B0+m bytes admits readings at L+5k exactly when
    ⌈(L+5k)/8⌉ = B0+m, i.e. 5k ∈ (u+8(m-1), u+8m]. Pinned for
    every residue class (C-prefixes, one instance per class):
    - u=0 (L=40): +1 byte admits only 45; +2 bytes admit the
      pair (50, 55).
    - u=1 (L=7, 47): already pinned in round 79 (R79-2): +1
      byte admits only 12 (resp. 52); +2 bytes admit (17, 22)
      (resp. (57, 62)). Cited, not re-pinned.
    - u=2 (L=14): +1 byte admits the pair (19, 24).
    - u=3 (L=29): +1 byte admits the pair (34, 39).
    - u=4 (L=36): +1 byte admits the pair (41, 46).
    - u=5 (L=51): +1 byte admits only 61; +2 bytes admit the
      pair (66, 71).
    - u=6 (L=18): +1 byte admits only 28; +2 bytes admit the
      pair (33, 38).
    - u=7 (L=25): +1 byte admits the pair (35, 40) -- the only
      class whose +1-byte pair starts at +10, not +5.
    So every residue class gets a pair at +1 or +2 bytes, and
    the +1-byte pair exists iff u ∈ {2,3,4,7} (L mod 8 ∈
    {6,5,4,1}); the R78-3 construction as stated (append one
    zero byte) produces a pair for exactly those four residues.
    The existential claim ("some repack gives a pair") holds for
    all eight residues. Both readings of every pair trap
    `.badFinalStack` (one pair pinned running below).

    R80-2 (NEW, executed): R79-1's non-zero tail was `.add`
    only. Every other 4-bit operator tail (`.sub` 0101, `.mul`
    0110, `.lt` 0111, `.eqNat` 1000, `.select` 1001) appended
    to the same A-prefix-4 (25 bits, final stack [2, 1]) behaves
    the same way under the guarded `decodeBounded`: the shorter
    reading (25) is rejected by the trailing-zero guard alone,
    and only the longer reading (29) survives. The guard's
    load-bearing property is not `.add`-specific. The longer
    readings' runs differ per operator (pinned below): `.sub`
    and `.mul` run to values, `.lt` runs to a boolean, `.eqNat`
    and `.select` trap -- so the same byte-ambiguity shape
    yields (trap, run) pairs for some operators and
    (trap, trap) pairs for others, and the guard is what keeps
    all of them unambiguous.

    NOT BROKEN: lane 1 rounds 97/98 re-run at HEAD (see post
    receipts). The general gap proof (`wireLengthGap_five`)
    and the receiver comparison stand as proved; R80-1/R80-2
    attack their scope, not their proofs. The R80-1 table is
    consistent with `wireLengthGap_five` (every pair differs
    by exactly 5).

    Scope: host-side Lean checks only (Lean 4.36.0). No `src/`
    change, no decoder change, no verifier or trust-boundary
    change. Unverified items 93 (R80-1), 94 (R80-2) added;
    item 89 (R78-3) gets the completed table as a note. -/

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

/-- Boundary unpack: exactly `⌈n/8⌉` bytes, trailing unused bits
    (positions `n .. 8*len-1`) all zero, else `none`. Returns the
    first `n` bits. -/
def unpackFirstN (bytes : List Nat) (n : Nat) : Option (List Bool) :=
  if bytes.length != (n + 7) / 8 then none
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

/-- C (8 ones), left-nested: 15 instructions, 84 bits, value 8. -/
def codeC84 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- A-prefix after 4 instructions (25 bits): final stack [2, 1],
    traps `.badFinalStack`. -/
def prefixP4A : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1]

/-! ## R80-1: the residue table -/

/-- Prefix bit-lengths: pushInt 1 is 7 bits, .add is 4 bits. -/
theorem prefix_lengths :
    (encodeCode (codeC84.take 2)).length = 14 ∧
    (encodeCode (codeC84.take 3)).length = 18 ∧
    (encodeCode (codeC84.take 4)).length = 25 ∧
    (encodeCode (codeC84.take 5)).length = 29 ∧
    (encodeCode (codeC84.take 6)).length = 36 ∧
    (encodeCode (codeC84.take 7)).length = 40 ∧
    (encodeCode (codeC84.take 9)).length = 51 := by decide

/-- u=2 (L=14, B0=2): +1 byte (3 bytes, 10 zero bits appended)
    admits the pair (19, 24). -/
def repack_u2_1 : List Nat :=
  packMSB (encodeCode (codeC84.take 2) ++ List.replicate 10 false)

theorem u2_1byte :
    (List.range 25).filterMap
      (fun n => (decodeBounded repack_u2_1 n).map (fun c => (n, c.length)))
      = [(19, 3), (24, 4)] := by decide

theorem u2_19_24 :
    decodeBounded repack_u2_1 19
      = some (codeC84.take 2 ++ [.pushNat 0]) ∧
    decodeBounded repack_u2_1 24
      = some (codeC84.take 2 ++ [.pushNat 0, .pushNat 0]) := by decide

/-- u=3 (L=29, B0=4): +1 byte (5 bytes, 11 zero bits appended)
    admits the pair (34, 39). -/
def repack_u3_1 : List Nat :=
  packMSB (encodeCode (codeC84.take 5) ++ List.replicate 11 false)

theorem u3_1byte :
    (List.range 41).filterMap
      (fun n => (decodeBounded repack_u3_1 n).map (fun c => (n, c.length)))
      = [(34, 6), (39, 7)] := by decide

/-- u=4 (L=36, B0=5): +1 byte (6 bytes, 12 zero bits appended)
    admits the pair (41, 46). -/
def repack_u4_1 : List Nat :=
  packMSB (encodeCode (codeC84.take 6) ++ List.replicate 12 false)

theorem u4_1byte :
    (List.range 49).filterMap
      (fun n => (decodeBounded repack_u4_1 n).map (fun c => (n, c.length)))
      = [(41, 7), (46, 8)] := by decide

/-- u=7 (L=25, B0=4): +1 byte (5 bytes, 15 zero bits appended)
    admits the pair (35, 40) -- the only class whose +1-byte
    pair starts at +10. -/
def repack_u7_1 : List Nat :=
  packMSB (encodeCode (codeC84.take 4) ++ List.replicate 15 false)

theorem u7_1byte :
    (List.range 41).filterMap
      (fun n => (decodeBounded repack_u7_1 n).map (fun c => (n, c.length)))
      = [(35, 6), (40, 7)] := by decide

theorem u7_35_40 :
    decodeBounded repack_u7_1 35
      = some (codeC84.take 4 ++ [.pushNat 0, .pushNat 0]) ∧
    decodeBounded repack_u7_1 40
      = some (codeC84.take 4 ++ [.pushNat 0, .pushNat 0, .pushNat 0]) := by
  decide

/-- u=0 (L=40, B0=5): +1 byte (6 bytes, 8 zero bits appended)
    admits only 45. -/
def repack_u0_1 : List Nat :=
  packMSB (encodeCode (codeC84.take 7) ++ List.replicate 8 false)

theorem u0_1byte :
    (List.range 49).filterMap
      (fun n => (decodeBounded repack_u0_1 n).map (fun c => (n, c.length)))
      = [(45, 8)] := by decide

/-- u=0: +2 bytes (7 bytes, 16 zero bits appended) admit the
    pair (50, 55). -/
def repack_u0_2 : List Nat :=
  packMSB (encodeCode (codeC84.take 7) ++ List.replicate 16 false)

theorem u0_2byte :
    (List.range 57).filterMap
      (fun n => (decodeBounded repack_u0_2 n).map (fun c => (n, c.length)))
      = [(50, 9), (55, 10)] := by decide

/-- u=5 (L=51, B0=7): +1 byte (8 bytes, 13 zero bits appended)
    admits only 61. -/
def repack_u5_1 : List Nat :=
  packMSB (encodeCode (codeC84.take 9) ++ List.replicate 13 false)

theorem u5_1byte :
    (List.range 65).filterMap
      (fun n => (decodeBounded repack_u5_1 n).map (fun c => (n, c.length)))
      = [(61, 11)] := by decide

/-- u=5: +2 bytes (9 bytes, 21 zero bits appended) admit the
    pair (66, 71). -/
def repack_u5_2 : List Nat :=
  packMSB (encodeCode (codeC84.take 9) ++ List.replicate 21 false)

theorem u5_2byte :
    (List.range 73).filterMap
      (fun n => (decodeBounded repack_u5_2 n).map (fun c => (n, c.length)))
      = [(66, 12), (71, 13)] := by decide

/-- u=6 (L=18, B0=3): +1 byte (4 bytes, 14 zero bits appended)
    admits only 28. -/
def repack_u6_1 : List Nat :=
  packMSB (encodeCode (codeC84.take 3) ++ List.replicate 14 false)

theorem u6_1byte :
    (List.range 33).filterMap
      (fun n => (decodeBounded repack_u6_1 n).map (fun c => (n, c.length)))
      = [(28, 5)] := by decide

/-- u=6: +2 bytes (5 bytes, 22 zero bits appended) admit the
    pair (33, 38). -/
def repack_u6_2 : List Nat :=
  packMSB (encodeCode (codeC84.take 3) ++ List.replicate 22 false)

theorem u6_2byte :
    (List.range 41).filterMap
      (fun n => (decodeBounded repack_u6_2 n).map (fun c => (n, c.length)))
      = [(33, 6), (38, 7)] := by decide

/-- R80-1 summary: the +1-byte pair exists iff u ∈ {2,3,4,7};
    every other residue gets its pair at +2 bytes. (u=1 is
    round 79's R79-2, cited in the header.) -/
theorem residueTable80 :
    (List.range 25).filterMap
      (fun n => (decodeBounded repack_u2_1 n).map (fun c => (n, c.length)))
      = [(19, 3), (24, 4)] ∧
    (List.range 41).filterMap
      (fun n => (decodeBounded repack_u3_1 n).map (fun c => (n, c.length)))
      = [(34, 6), (39, 7)] ∧
    (List.range 49).filterMap
      (fun n => (decodeBounded repack_u4_1 n).map (fun c => (n, c.length)))
      = [(41, 7), (46, 8)] ∧
    (List.range 41).filterMap
      (fun n => (decodeBounded repack_u7_1 n).map (fun c => (n, c.length)))
      = [(35, 6), (40, 7)] ∧
    (List.range 49).filterMap
      (fun n => (decodeBounded repack_u0_1 n).map (fun c => (n, c.length)))
      = [(45, 8)] ∧
    (List.range 57).filterMap
      (fun n => (decodeBounded repack_u0_2 n).map (fun c => (n, c.length)))
      = [(50, 9), (55, 10)] ∧
    (List.range 65).filterMap
      (fun n => (decodeBounded repack_u5_1 n).map (fun c => (n, c.length)))
      = [(61, 11)] ∧
    (List.range 73).filterMap
      (fun n => (decodeBounded repack_u5_2 n).map (fun c => (n, c.length)))
      = [(66, 12), (71, 13)] ∧
    (List.range 33).filterMap
      (fun n => (decodeBounded repack_u6_1 n).map (fun c => (n, c.length)))
      = [(28, 5)] ∧
    (List.range 41).filterMap
      (fun n => (decodeBounded repack_u6_2 n).map (fun c => (n, c.length)))
      = [(33, 6), (38, 7)] :=
  ⟨u2_1byte, u3_1byte, u4_1byte, u7_1byte, u0_1byte, u0_2byte,
    u5_1byte, u5_2byte, u6_1byte, u6_2byte⟩

/-- Both readings of the u=2 pair trap on the final stack
    (trap, trap) -- the pair is ambiguous in decoding, not in
    running to different values. -/
theorem u2_pair_runs :
    run 8 3 [] (codeC84.take 2 ++ [.pushNat 0])
      = .inl (.error .badFinalStack) ∧
    run 8 4 [] (codeC84.take 2 ++ [.pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack) := by
  constructor <;> rfl

/-! ## R80-2: every 4-bit operator tail -/

/-- The operator-tail byte lists: prefix bits ++ the 4-bit
    operator tag, packed MSB-first. -/
def tailSubBytes : List Nat :=
  packMSB (encodeCode prefixP4A ++ encodeInstr .sub)

def tailMulBytes : List Nat :=
  packMSB (encodeCode prefixP4A ++ encodeInstr .mul)

def tailLtBytes : List Nat :=
  packMSB (encodeCode prefixP4A ++ encodeInstr .lt)

def tailEqNatBytes : List Nat :=
  packMSB (encodeCode prefixP4A ++ encodeInstr .eqNat)

def tailSelectBytes : List Nat :=
  packMSB (encodeCode prefixP4A ++ encodeInstr .select)

/-- R80-2: `.sub` tail -- only the longer reading (29) survives. -/
theorem tailSub_sweep :
    (List.range 33).filterMap
      (fun n => (decodeBounded tailSubBytes n).map (fun c => (n, c.length)))
      = [(29, 5)] := by decide

theorem tailSub_25_none :
    decodeBounded tailSubBytes 25 = none := by decide

theorem tailSub_29 :
    decodeBounded tailSubBytes 29 = some (prefixP4A ++ [.sub]) := by decide

/-- R80-2: `.mul` tail -- only the longer reading (29) survives. -/
theorem tailMul_sweep :
    (List.range 33).filterMap
      (fun n => (decodeBounded tailMulBytes n).map (fun c => (n, c.length)))
      = [(29, 5)] := by decide

theorem tailMul_25_none :
    decodeBounded tailMulBytes 25 = none := by decide

theorem tailMul_29 :
    decodeBounded tailMulBytes 29 = some (prefixP4A ++ [.mul]) := by decide

/-- R80-2: `.lt` tail -- only the longer reading (29) survives. -/
theorem tailLt_sweep :
    (List.range 33).filterMap
      (fun n => (decodeBounded tailLtBytes n).map (fun c => (n, c.length)))
      = [(29, 5)] := by decide

theorem tailLt_25_none :
    decodeBounded tailLtBytes 25 = none := by decide

theorem tailLt_29 :
    decodeBounded tailLtBytes 29 = some (prefixP4A ++ [.lt]) := by decide

/-- R80-2: `.eqNat` tail -- only the longer reading (29) survives. -/
theorem tailEqNat_sweep :
    (List.range 33).filterMap
      (fun n => (decodeBounded tailEqNatBytes n).map (fun c => (n, c.length)))
      = [(29, 5)] := by decide

theorem tailEqNat_25_none :
    decodeBounded tailEqNatBytes 25 = none := by decide

theorem tailEqNat_29 :
    decodeBounded tailEqNatBytes 29 = some (prefixP4A ++ [.eqNat]) := by decide

/-- R80-2: `.select` tail -- only the longer reading (29) survives. -/
theorem tailSelect_sweep :
    (List.range 33).filterMap
      (fun n => (decodeBounded tailSelectBytes n).map (fun c => (n, c.length)))
      = [(29, 5)] := by decide

theorem tailSelect_25_none :
    decodeBounded tailSelectBytes 25 = none := by decide

theorem tailSelect_29 :
    decodeBounded tailSelectBytes 29 = some (prefixP4A ++ [.select]) := by decide

/-- The longer readings' run outcomes: `.sub` runs to 1,
    `.mul` runs to 2, `.lt` runs to false, `.eqNat` traps
    `.typeMismatch` (ints, not nats), `.select` traps
    `.stackUnderflow` (needs 3 stack elements, has 2). The
    rejected shorter reading would trap `.badFinalStack`. -/
theorem tailSub_runs :
    run 8 5 [] (prefixP4A ++ [.sub]) = .inl (.ok (.int 1)) ∧
    run 8 4 [] prefixP4A = .inl (.error .badFinalStack) := by
  constructor <;> rfl

theorem tailMul_runs :
    run 8 5 [] (prefixP4A ++ [.mul]) = .inl (.ok (.int 2)) := by rfl

theorem tailLt_runs :
    run 8 5 [] (prefixP4A ++ [.lt]) = .inl (.ok (.bool false)) := by rfl

theorem tailEqNat_runs :
    run 8 5 [] (prefixP4A ++ [.eqNat])
      = .inl (.error .typeMismatch) := by rfl

theorem tailSelect_runs :
    run 8 5 [] (prefixP4A ++ [.select])
      = .inl (.error .stackUnderflow) := by rfl

/-- R80-2 summary: all five operator tails are unambiguous only
    because of the guard; their longer readings split into
    (trap, run) for `.sub`/`.mul`/`.lt` and (trap, trap) for
    `.eqNat`/`.select`. -/
theorem tailRuns80 :
    run 8 5 [] (prefixP4A ++ [.sub]) = .inl (.ok (.int 1)) ∧
    run 8 5 [] (prefixP4A ++ [.mul]) = .inl (.ok (.int 2)) ∧
    run 8 5 [] (prefixP4A ++ [.lt]) = .inl (.ok (.bool false)) ∧
    run 8 5 [] (prefixP4A ++ [.eqNat])
      = .inl (.error .typeMismatch) ∧
    run 8 5 [] (prefixP4A ++ [.select])
      = .inl (.error .stackUnderflow) ∧
    run 8 4 [] prefixP4A = .inl (.error .badFinalStack) :=
  ⟨tailSub_runs.1, tailMul_runs, tailLt_runs, tailEqNat_runs,
    tailSelect_runs, tailSub_runs.2⟩

#print axioms u2_1byte
#print axioms u2_19_24
#print axioms u3_1byte
#print axioms u4_1byte
#print axioms u7_1byte
#print axioms u7_35_40
#print axioms u0_1byte
#print axioms u0_2byte
#print axioms u5_1byte
#print axioms u5_2byte
#print axioms u6_1byte
#print axioms u6_2byte
#print axioms residueTable80
#print axioms u2_pair_runs
#print axioms tailSub_sweep
#print axioms tailSub_25_none
#print axioms tailSub_29
#print axioms tailMul_sweep
#print axioms tailMul_25_none
#print axioms tailMul_29
#print axioms tailLt_sweep
#print axioms tailLt_25_none
#print axioms tailLt_29
#print axioms tailEqNat_sweep
#print axioms tailEqNat_25_none
#print axioms tailEqNat_29
#print axioms tailSelect_sweep
#print axioms tailSelect_25_none
#print axioms tailSelect_29
#print axioms tailSub_runs
#print axioms tailMul_runs
#print axioms tailLt_runs
#print axioms tailEqNat_runs
#print axioms tailSelect_runs
#print axioms tailRuns80
