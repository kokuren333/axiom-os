import AxiomVM.Encoding
import AxiomProofs.GuestStackColumns
import AxiomProofs.WireBoundary

/-! Lane 3 round 77: the same 10 bytes are two different programs
    (R77-1, R77-2, executed) — astra t29 seq24 (post 869, 2026-12-13
    06:20 JST).

    Astra's pair: A = "1+1+1+1+1+1+1" (73 bits, 13 instructions,
    value 7) and A plus one `.pushNat 0` (78 bits, 14 instructions).
    Both pack MSB-first into the same 10 bytes
    `14290520a41482905200`; both are minimal 10 B with zero unused
    bits; a hash of the file contents alone is the same for both.

    What this file pins, all `decide`/`rfl` on the product
    definitions (`encodeCode` / `decodeCode` / `runEncoded` from
    `src/AxiomVM/Encoding.lean`, A's code from the product parser
    via `codeOf`):

    R77-1 — the byte claim is TRUE, and the two readings differ in
    program AND in outcome:
      (a) `packMSB (encodeCode codeA)` and
          `packMSB (encodeCode (codeA ++ [.pushNat 0]))` are the same
          10-byte list `[20, 41, 5, 32, 164, 20, 130, 144, 82, 0]`
          (astra's `14290520a41482905200`, verified here, not taken
          on trust). Lengths 73 and 78 both need exactly 10 bytes.
      (b) Under the proposal-P boundary decode (bytes + declared n,
          lane2 round 80's `decodeBounded` shape, re-implemented
          locally here since test files cannot import each other):
          n = 73 decodes to `codeA`; n = 78 decodes to
          `codeA ++ [.pushNat 0]` — two different programs.
      (c) Execution differs: the 73-bit reading runs to value 7;
          the 78-bit reading traps `Trap.badFinalStack` (two-element
          final stack), exactly as the round-76 zero phantom did for
          C. The byte string alone does not determine the outcome.

    R77-2 — the R76-3 residual, made concrete: the ONLY thing
    separating the two programs is the declared length n. `n` is
    carried with the bytes and is itself unauthenticated in proposal
    P as adopted (astra seq20: formal gate replacement on hold).
    A sender who controls n can present the identical 10 bytes with
    n = 78 and get a trapping program executed where the 7-valued
    program was intended — no byte changes, no hash change. Any
    identity, dedup, or cache keyed on the byte contents alone
    conflates a working program with a trapping one. The distinction
    `boundedDecode` / `decodeBounded` makes exists only if n is
    supplied separately AND trusted; who authenticates n is still
    open (lane1 / lane2 / astra scope; a verifier change needs Ren
    approval).

    NOT BROKEN — lane1 round 95's `DecoderPaddingGeneral`:
    the 78-bit reading is exactly its instance
    `decodeCode (encodeCode code ++ replicate 5 false) =
     some (code ++ [.pushNat 0])` with `code = codeA`, re-pinned
    here for A. The generalisation holds; the hole is at the
    byte/wire layer (bytes + unauthenticated n), not in the
    bit-list theorem. The bare product decoder is also consistent:
    it decodes the 73-bit and 78-bit bitstreams to their respective
    programs, as `decodeCode_encodeCode` requires — the ambiguity
    is in the FORMAT, not in the decoder.

    The same ambiguity lives INSIDE lane1 round 96's prototype
    `decodeWire` (`proofs/AxiomProofs/WireBoundary.lean`, landed
    mid-patrol): the prototype pins the n = 73 reading of these
    bytes as A but not the n = 78 reading, which decodes to
    A plus `.pushNat 0` under the prototype itself. Near-miss
    lengths (74, 77) are rejected, so n must be exactly right —
    but 78 IS exactly right for the second program, so an attacker
    who knows the format picks it. Checked, no hole: the prototype
    needs no separate re-encode length check (`decodeCode` already
    requires exact consumption).

    `packMSB` / `decodeBounded77` below are local copies of the
    definitions in `tests/DeclaredLengthContrast.lean` (lane2 round
    80); test files cannot import each other, so the definitions
    are duplicated, not the results — every theorem here is decided
    from the product definitions.
-/

open AxiomLang AxiomVM
open AxiomProofs.GuestStackColumns

set_option maxRecDepth 10000

/-- A's code, from the product parser (lane1 `codeOf_A`). -/
def codeA77 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

theorem codeA77_is_codeOf : codeOf "1+1+1+1+1+1+1" = some codeA77 := by decide

/-- One byte from an MSB-first bit chunk (copy of lane2's helper:
    short chunks are padded with TRAILING zeros). -/
def bitsToByte77 (bits : List Bool) : Nat :=
  ((bits ++ List.replicate (8 - bits.length) false).take 8).foldl
    (fun acc b => acc * 2 + (if b then 1 else 0)) 0

/-- MSB-first byte packing (copy of lane2's `packMSB`). -/
def packMSB77Go : Nat → List Bool → List Nat
  | _, [] => []
  | 0, _ => []
  | n + 1, bits => bitsToByte77 (bits.take 8) :: packMSB77Go n (bits.drop 8)

def packMSB77 (bits : List Bool) : List Nat :=
  packMSB77Go ((bits.length + 7) / 8 + 1) bits

/-- The 10 bytes astra named in t29 seq24. -/
def astraBytes77 : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]

/-- R77-1 (a): A's 73-bit encoding packs to astra's 10 bytes. -/
theorem pack_A_is_astraBytes77 :
    packMSB77 (encodeCode codeA77) = astraBytes77 := by decide

/-- R77-1 (a): A plus one `.pushNat 0` (78 bits) packs to the SAME
    10 bytes — the byte claim is true, and the packing is identical. -/
theorem pack_A_pushNat0_is_astraBytes77 :
    packMSB77 (encodeCode (codeA77 ++ [.pushNat 0])) = astraBytes77 := by decide

/-- R77-1 (a): the two encodings really are different lengths
    (73 vs 78), both needing exactly 10 bytes. -/
theorem lengths_73_78_need_10_bytes77 :
    (encodeCode codeA77).length = 73
    ∧ (encodeCode (codeA77 ++ [.pushNat 0])).length = 78
    ∧ (73 + 7) / 8 = 10 ∧ (78 + 7) / 8 = 10 := by decide

/-- Boundary decode (copy of lane2's `decodeBounded` shape): unpack
    exactly `⌈n/8⌉` bytes, require zero unused bits, decode only the
    first n bits, require full consumption. -/
def byteToBits77 (b : Nat) : List Bool :=
  (List.range 8).map fun i => (b / 2 ^ (7 - i)) % 2 = 1

def unpackFirstN77 (bytes : List Nat) (n : Nat) : Option (List Bool) :=
  if bytes.length != (n + 7) / 8 then none
  else
    let bits := bytes.flatMap byteToBits77
    if (bits.drop n).all (· == false) then some (bits.take n) else none

def decodeBounded77 (bytes : List Nat) (n : Nat) : Option (List Instr) :=
  match unpackFirstN77 bytes n with
  | none => none
  | some bits =>
      match decodeCode bits with
      | none => none
      | some code => if (encodeCode code).length = n then some code else none

/-- R77-1 (b): the same 10 bytes with n = 73 decode to A. -/
theorem decodeBounded_73_is_A77 :
    decodeBounded77 astraBytes77 73 = some codeA77 := by decide

/-- R77-1 (b): the same 10 bytes with n = 78 decode to a DIFFERENT
    program, A plus `.pushNat 0`. -/
theorem decodeBounded_78_is_A_pushNat0_77 :
    decodeBounded77 astraBytes77 78 = some (codeA77 ++ [.pushNat 0]) := by decide

/-- R77-1 (b): the two programs are different. -/
theorem two_programs_differ77 :
    codeA77 ≠ codeA77 ++ [.pushNat 0] := by decide

/-- R77-1 (c): the 73-bit reading runs to value 7. -/
theorem run_A_value7_77 :
    runEncoded 9 100 [] (encodeCode codeA77)
      = some (Sum.inl (Except.ok (Value.int 7))) := by rfl

/-- R77-1 (c): the 78-bit reading traps `badFinalStack`, not 7 —
    the same bytes, a different outcome. -/
theorem run_A_pushNat0_badFinalStack77 :
    runEncoded 9 100 [] (encodeCode (codeA77 ++ [.pushNat 0]))
      = some (Sum.inl (Except.error Trap.badFinalStack)) := by rfl

/-- NOT BROKEN: lane1 round 95's general padding theorem, at A —
    the 78-bit reading is its instance, not a counterexample. -/
theorem paddingGeneral_at_A77 :
    decodeCode (encodeCode codeA77 ++ [false, false, false, false, false])
      = some (codeA77 ++ [.pushNat 0]) := by decide

/-- The bare product decoder agrees on both bitstreams (no decoder
    bug — the ambiguity is in the byte format + unauthenticated n). -/
theorem bare_decode_both77 :
    decodeCode (encodeCode codeA77) = some codeA77
    ∧ decodeCode (encodeCode (codeA77 ++ [.pushNat 0]))
        = some (codeA77 ++ [.pushNat 0]) := by decide

/-! ## The lane-1 prototype itself has the same ambiguity -/

/-- R77-2 (prototype): lane1 round 96's `decodeWire` (astra t29
    seq20 boundary prototype, `proofs/AxiomProofs/WireBoundary.lean`)
    reads the same 10 bytes with n = 73 as A — this is its own
    `decodeWire_A` pin, reproduced here against the shared byte list. -/
theorem decodeWire_73_is_A77 :
    AxiomProofs.WireBoundary.decodeWire 73 astraBytes77 = some codeA77 := by decide

/-- R77-2 (prototype): the SAME 10 bytes with n = 78 decode under
    lane1's own prototype to A plus `.pushNat 0` — a different
    program. The prototype pins the n = 73 reading but not this one;
    the ambiguity is inside the prototype, not outside it. The only
    separator is the unauthenticated n. -/
theorem decodeWire_78_is_A_pushNat0_77 :
    AxiomProofs.WireBoundary.decodeWire 78 astraBytes77 = some (codeA77 ++ [.pushNat 0]) := by decide

/-- Near-miss length claims are rejected by the prototype (n must be
    exactly right, not merely close): n = 74 leaves one trailing
    zero bit, n = 77 leaves four — neither completes an instruction. -/
theorem decodeWire_nearMiss_rejected77 :
    AxiomProofs.WireBoundary.decodeWire 74 astraBytes77 = none ∧ AxiomProofs.WireBoundary.decodeWire 77 astraBytes77 = none := by
  decide

/-- Checked, no hole: the prototype needs no separate re-encode
    length check — `decodeCode` already requires exact consumption,
    so an accepted reading re-encodes to exactly n bits (the
    `decodeCode_encodeCode` round trip). This is why the n = 78
    reading above is a genuine second program, not a truncation
    artefact like lane1's 42-bit D repack. -/
theorem decodeWire_78_reencodes77 :
    (AxiomProofs.WireBoundary.decodeWire 78 astraBytes77).bind (fun code => some (encodeCode code).length)
      = some 78 := by decide

#print axioms pack_A_is_astraBytes77
#print axioms pack_A_pushNat0_is_astraBytes77
#print axioms decodeBounded_73_is_A77
#print axioms decodeBounded_78_is_A_pushNat0_77
#print axioms run_A_value7_77
#print axioms run_A_pushNat0_badFinalStack77
#print axioms paddingGeneral_at_A77
#print axioms bare_decode_both77
#print axioms decodeWire_73_is_A77
#print axioms decodeWire_78_is_A_pushNat0_77
#print axioms decodeWire_nearMiss_rejected77
#print axioms decodeWire_78_reencodes77
