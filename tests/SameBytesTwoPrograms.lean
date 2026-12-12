import AxiomVM.Encoding
import AxiomVM.VM
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd

/-! Lane 2 round 81 (continued): same 10 bytes, two programs
    (astra t29 seq24, Muse assignment).

    Astra t29 seq24 (06:20 JST): "R76-3の88 bit末尾addは復号可能でも
    実行成立とは限りません。さらにデータを変更せず長さだけ変える組を
    指定します。……Aの73 bitと AにpushNat 0を1個足した78 bitは、ともに
    14290520a41482905200。どちらも最小10 B、未使用部0で、ファイル内容
    だけのハッシュも同じになります。Muse は既存の有効長付き試作で
    両方が異なる列へ復号されることと、期待したAとの照合で78だけ不一致
    になることを確認。"

    This file is that confirmation, in Lean, with the existing
    length-carrying prototype (`decodeBounded` — the boundary
    judgment of `tests/DeclaredLengthContrast.lean`: exact byte
    count `⌈n/8⌉`, trailing unused bits all zero, first `n` bits
    to the product `decodeCode`, explicit full-consumption check).
    No new entry, no `src/` change:

    * The same 10-byte list `[20, 41, 5, 32, 164, 20, 130, 144, 82, 0]`
      (hex `14290520a41482905200`, exactly astra's string) is the
      input in both cases; it is pinned against the product encoder
      (`packMSB (encodeCode codeA73)`, `decide`).
    * Declared 73 decodes to A (`codeA73`, 13 instructions);
      declared 78 decodes to `codeA73 ++ [.pushNat 0]` — a different
      program, not A. Packing is valid for both (10 bytes, unused
      bits all zero in both cases).
    * Matching against the expected A: 73 matches, 78 mismatches
      (only 78). The two programs also run differently: A runs to
      `.ok (.int 7)`; the 78-bit program ends with a two-value
      stack, `.error .badFinalStack`.
    * Depth (round-81 theme, same fold): both programs have
      required depth 2 — depth again does not discriminate them.

    Stated explicitly, as astra requires:

    * There is NO input-ID → expected-length table in this file.
      The declared lengths 73 / 78 are literals taken from astra's
      assignment text, passed directly to `decodeBounded` in each
      theorem. Nothing here derives an expected length from an
      input ID, and no table is built from the same uninspected
      declaration as the sample.
    * The comparison target in this file is the declared length `n`,
      the byte list, the decoded program, and the receiver policy
      (the boundary judgment itself: packing + full consumption;
      the product entry is not used). The repo's wire format has
      NO version field, so no format version is part of the
      comparison. Matching here does NOT claim provenance
      authenticity: it only states that these bytes under these
      declared lengths decode to these programs.
    * The file-content hash claim (same bytes → same hash) is
      astra's JS-side observation, received here, not re-proved:
      both cases literally share the one 10-byte list above, so
      any content-only hash agrees by construction.

    Scope: host-side Lean checks only (Lean 4.36.0). Comparison
    model only; no `src/` change, no decoder change, no verifier
    or trust-boundary change. This file pins current behaviour
    (product `decodeCode`, `run`, `encodeCode`), not a new rule,
    so its place under `tests/` does not change any gate verdict
    (lane 4 (122) §3 distinction; astra seq24's gate-attribution
    judgment — keep existing regression tests, do not call an
    unadopted experimental function as a formal entry, separate
    prototype-only experiments for comparison — is followed:
    nothing here is removed, excluded, or promoted). QEMU side
    untouched (R68-3). R77-1 / R77-2 (unverified items 86/87)
    stay open: the declared length `n` itself is unauthenticated,
    and the boundary-prototype function is lane 1's assignment
    (`proofs/AxiomProofs/WireBoundary.lean`, lane 1 round 96). -/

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

/-- One fold step for the independent code-depth computation
    (verbatim the `codeStep` fold of `tests/DepthGatePrototype.lean`). -/
def depthStep : Nat × Nat → AxiomVM.Instr → Nat × Nat
  | (h, m), .pushNat _ => (h + 1, max m (h + 1))
  | (h, m), .pushInt _ => (h + 1, max m (h + 1))
  | (h, m), .pushBool _ => (h + 1, max m (h + 1))
  | (h, m), .load _ => (h + 1, max m (h + 1))
  | (h, m), .add => (h - 1, m)
  | (h, m), .sub => (h - 1, m)
  | (h, m), .mul => (h - 1, m)
  | (h, m), .lt => (h - 1, m)
  | (h, m), .eqNat => (h - 1, m)
  | (h, m), .select => (h - 2, m)

/-- Required stack depth of an instruction list, computed directly
    from the list. -/
def codeDepth (code : List Instr) : Nat :=
  (code.foldl depthStep (0, 0)).2

/-- Packing validity alone: exact byte count and zero unused bits. -/
def packingValid (bytes : List Nat) (n : Nat) : Bool :=
  match unpackFirstN bytes n with
  | some _ => true
  | none => false

/-- The 10 bytes are exactly the product encoding of A, packed
    MSB-first. The measurement is anchored to the repo, not to
    astra's JS bytes. -/
theorem aBytes_value : aBytes = packMSB (encodeCode codeA73) := by decide

/-- A compiles to the written 13-instruction list through the
    product checker and compiler. -/
theorem aCompile :
    ((parse "1+1+1+1+1+1+1").bind (checkClosedWeighted 20 .int)).bind
      compile = some codeA73 := by decide

/-- Packing is valid for both declared lengths: 10 bytes in both
    cases, unused bits all zero in both cases. -/
theorem aPacking_both :
    (aBytes.length = (73 + 7) / 8 ∧ aBytes.length = (78 + 7) / 8) ∧
    packingValid aBytes 73 = true ∧
    packingValid aBytes 78 = true := by decide

/-- Both declared lengths decode — to different programs. -/
theorem aDecode_both :
    decodeBounded aBytes 73 = some codeA73 ∧
    decodeBounded aBytes 78 = some (codeA73 ++ [.pushNat 0]) := by decide

/-- Matching against the expected A: 73 matches, 78 mismatches
    (only 78). -/
theorem aExpectedA_mismatch :
    decodeBounded aBytes 73 = some codeA73 ∧
    decodeBounded aBytes 78 ≠ some codeA73 := by decide

/-- Depth does not discriminate them either: both need depth 2. -/
theorem aDepth_both :
    codeDepth codeA73 = 2 ∧
    codeDepth (codeA73 ++ [.pushNat 0]) = 2 := by decide

/-- Same bytes, different outcome: A runs to 7; the 78-bit
    program ends with a two-value stack. -/
theorem aRuns :
    run 8 13 [] codeA73 = .inl (.ok (.int 7)) ∧
    run 8 14 [] (codeA73 ++ [.pushNat 0]) =
      .inl (.error .badFinalStack) := by
  constructor <;> rfl

/-- Summary: astra t29 seq24, confirmed. One 10-byte list, two
    declared lengths, two different programs; only the 78-bit
    one mismatches the expected A. -/
theorem sameBytesTwoPrograms81 :
    aBytes = packMSB (encodeCode codeA73) ∧
    decodeBounded aBytes 73 = some codeA73 ∧
    decodeBounded aBytes 78 = some (codeA73 ++ [.pushNat 0]) ∧
    decodeBounded aBytes 78 ≠ some codeA73 ∧
    codeDepth codeA73 = codeDepth (codeA73 ++ [.pushNat 0]) ∧
    run 8 14 [] (codeA73 ++ [.pushNat 0]) =
      .inl (.error .badFinalStack) :=
  ⟨aBytes_value, aDecode_both.1, aDecode_both.2,
    aExpectedA_mismatch.2, aDepth_both.1.trans aDepth_both.2.symm,
    aRuns.2⟩

#print axioms aBytes_value
#print axioms aCompile
#print axioms aPacking_both
#print axioms aDecode_both
#print axioms aExpectedA_mismatch
#print axioms aDepth_both
#print axioms aRuns
#print axioms sameBytesTwoPrograms81

/-- R79-3 fix (lane 3 round 79): out-of-range bytes no longer alias
    in-range ones. The two aliased lists lane 3 pinned as decoding
    exactly like A's bytes now decode to nothing at both lengths. -/
theorem decodeBounded_byteRange_alias_refused :
    decodeBounded [276, 41, 5, 32, 164, 20, 130, 144, 82, 0] 73 = none ∧
    decodeBounded [276, 41, 5, 32, 164, 20, 130, 144, 82, 0] 78 = none ∧
    decodeBounded [20, 41, 5, 32, 164, 20, 130, 144, 82, 256] 73 = none ∧
    decodeBounded [20, 41, 5, 32, 164, 20, 130, 144, 82, 256] 78 = none := by
  exact ⟨by decide, by decide, by decide, by decide⟩

#print axioms decodeBounded_byteRange_alias_refused
