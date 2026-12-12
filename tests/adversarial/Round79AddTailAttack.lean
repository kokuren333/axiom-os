import AxiomVM.Encoding
import AxiomVM.VM
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd
import AxiomProofs.WireBoundary
import AxiomProofs.ReceiverRecompile

/-! Lane 3 round 79: the trailing-zero guard is load-bearing, and
    the R78-3 one-extra-byte construction does not generalize.

    Base: lane 2 round 81 (`05ef71e`) + lane 3 round 78
    (`58dae68` / `271e42d`). Helpers (`packMSB`,
    `unpackFirstN`, `decodeBounded`, `codeDepth`) are verbatim
    copies of lane 2 round 81's (`tests/SameBytesTwoPrograms.lean`,
    `tests/DeclaredLengthDepth.lean`); the theorems are all
    `decide`/`rfl` over the product `decodeCode`/`run`, so the
    attack is against the product boundary judgment, not against
    lane 2's copies.

    R79-1 (NEW, executed): a NON-ZERO phantom tail. Every
    phantom found so far (R77-1, R78-2, R78-3, R78-4) is a chain
    of `.pushNat 0` -- five zero bits each -- because the
    boundary decoder's trailing-zero guard rejects any shorter
    reading whose unused tail is non-zero. This file tests the
    first non-zero tail: a 4-bit `.add` (`0100`) appended to an
    instruction-boundary prefix whose final stack has two
    elements. Under the guarded `decodeBounded` the shorter
    reading is rejected (`none`: the tail `0100` is non-zero)
    and only the longer reading survives -- and that longer
    reading RUNS to a value, it does not trap. Three instances
    (A-prefix-4, A-prefix-6, D-prefix-4). The guard, not the
    decoder, is what keeps this tail unambiguous.
    The counterfactual is pinned in the same file: a guard-less
    variant `decodeBoundedNG` (same byte-count rule, same
    full-consumption check, trailing-zero check removed) admits
    BOTH readings from the SAME bytes -- shorter traps
    `.badFinalStack`, longer runs to a value. That is a
    (trap, run) same-bytes pair, the direction no earlier round
    produced (all earlier pairs were (run, trap) or
    (trap, trap)). The guard is load-bearing: removing it
    re-opens the ambiguity in a new direction. The NG variant
    lives only in this attack file; it is NOT a proposed change
    to the product decoder.

    R79-2 (NEW, executed): R78-3's one-extra-byte construction
    does not generalize. R78-3 showed a 69-bit A-prefix (L mod 8
    = 5) whose +1-byte repack decodes at two lengths (74, 79).
    For C-prefixes with L mod 8 = 7 (after 1 instruction, L=7;
    after 8 instructions, L=47) the +1-byte repack admits only
    ONE length (12, resp. 52); the pair (17, 22), resp.
    (57, 62), needs +2 bytes. The number of extra zero bytes a
    pair needs depends on L mod 8; the R78-3 construction as
    stated (append one zero byte) fails to produce a pair for
    these residues. The existential claim ("some repack gives a
    pair") survives -- the uniform construction does not.

    R79-3 (NEW, executed): the test-side boundary copy has NO
    byte-range guard, and the prototype DOES -- the two boundary
    functions disagree on out-of-range input. Lane 2 round 81's
    `decodeBounded` form (reused verbatim by lane 3 rounds 77/78
    and by this file) computes each byte's bits as
    `(b / 2 ^ (7 - i)) % 2`, which depends only on `b % 256`:
    byte 276 unpacks exactly like byte 20, byte 256 exactly
    like byte 0. The aliased lists `[276, 41, 5, 32, 164, 20,
    130, 144, 82, 0]` and `[20, 41, 5, 32, 164, 20, 130, 144,
    82, 256]` decode under `decodeBounded` at exactly the same
    lengths as A's bytes (73 -> A, 78 -> A ++ [.pushNat 0]) --
    different byte lists, same programs, at every length. The
    prototype `decodeWire` refuses both (guard (ii), bytes <
    256, pinned `decodeWire_byteOverRange`). So the "same bytes"
    of R77-1/R78-1 was established through a copy whose byte
    layer is not canonical: byte identity does not imply bit
    identity there. The R77/R78 conclusions stand for in-range
    bytes (all their pins use in-range lists); the copy's byte
    layer is the hole, and lane 1 round 98's "comparison
    equivalent to the boundary check" is proved for the
    prototype's boundary only -- it does not transfer to the
    copy.

    R79-4 (NEW, executed): the receiver-recompile comparison
    does not determine n, and at the wire-length declaration it
    refuses a genuine program. Lane 1 round 98's
    `receiverAccept` is equivalent to `decodeWire` (proved), so
    it inherits every verdict: A 73/78 both accepted (re-pinned
    here), the R79-1 `.add`-tail bytes accepted only at 29 (the
    running reading) and refused at 25. For C's 11 bytes (the
    exact bytes dot's QEMU work sends,
    `14290520a4148290520a40`): accepted at n=84, REFUSED at
    n=88 -- the wire-length declaration (11 bytes x 8 bits).
    The comparison derives length/content from its own recompile
    only AFTER a declared n is supplied; nothing in the
    prototype tells the receiver whether the sender meant 84 or
    88, and the natural wire-length declaration refuses a
    genuine program. Combined with R77-2 (n unauthenticated),
    the receiver's acceptance still hinges entirely on the
    sender's declaration -- the comparison adds a derivation,
    not a determination. Which n dot declares is dot's scope
    (unconfirmed here); the accept-84 / refuse-88 contrast on
    the same bytes is pinned.

    NOT BROKEN: the guarded `decodeBounded` admits no
    (trap, run) pair from any of the three `.add`-tail byte
    lists (single reading each); astra t29 seq29's "difference
    is only 5" is consistent with these results (the only
    both-decodable tails remain the all-zero `.pushNat 0`
    chains, difference 5). Lane 2 round 81's pinned claims were
    re-run at HEAD (see post receipts). Lane 1 rounds 97/98
    re-run at HEAD: `DecoderPhantomWindow`,
    `WireLengthGap`, `ReceiverRecompile` all exit 0, no
    warnings, axioms as claimed -- the general gap proof and
    the comparison equivalence stand as proved; R79-3/R79-4
    attack their scope and transfer, not their proofs.

    Scope: host-side Lean checks only (Lean 4.36.0). Comparison
    model only; no `src/` change, no decoder change, no verifier
    or trust-boundary change. Unverified items 90 (R79-1), 91
    (R79-3), 92 (R79-4) added; R79-2 is a refinement of item 89
    (noted there). -/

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

/-- Guard-less boundary decode (ATTACK MODEL ONLY, not a proposed
    change): same byte-count rule and full-consumption check as
    `decodeBounded`, but the trailing-zero check is removed. Used
    to show the guard is load-bearing. -/
def unpackFirstN_NG (bytes : List Nat) (n : Nat) : Option (List Bool) :=
  if bytes.length != (n + 7) / 8 then none
  else some ((unpackBytes bytes).take n)

def decodeBoundedNG (bytes : List Nat) (n : Nat) : Option (List Instr) :=
  match unpackFirstN_NG bytes n with
  | none => none
  | some bits =>
      match decodeCode bits with
      | none => none
      | some code => if (encodeCode code).length = n then some code else none

/-- A (7 ones), left-nested: 13 instructions, 73 bits, value 7. -/
def codeA73 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- C (8 ones), left-nested: 15 instructions, 84 bits, value 8. -/
def codeC84 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- The shared 10 bytes: hex `14290520a41482905200`. -/
def aBytes : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]

/-- D's 6 bytes: hex `142c82e17910`. -/
def dBytes : List Nat := [20, 44, 130, 225, 121, 16]

/-- A-prefix after 4 instructions (25 bits): final stack [2, 1],
    traps `.badFinalStack`. -/
def prefixP4A : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1]

/-- A-prefix after 6 instructions (36 bits): final stack [2, 2],
    traps `.badFinalStack`. -/
def prefixP6A : List Instr := codeA73.take 6

/-- D-prefix after 4 instructions (28 bits): final stack [3, 3],
    traps `.badFinalStack`. -/
def prefixP4D : List Instr :=
  [.pushInt 1, .pushInt 2, .add, .pushInt 3]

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

/-- The receiver's actual stack limit: the `maxStack := 9` literal
    in `artifactState` and in `sessionSpawnRaw`. Test-side mirror. -/
def receiverMaxStack : Nat := 9

/-- Depth-gate verdict for a decoded program: its required depth
    must fit the receiver's actual limit. -/
def codeDepthAdmits (code : List Instr) : Bool :=
  codeDepth code ≤ receiverMaxStack

/-- The `.add`-tail byte lists: prefix bits ++ `0100`, packed
    MSB-first with trailing-zero padding. -/
def addTailA : List Nat :=
  packMSB (encodeCode prefixP4A ++ encodeInstr .add)

def addTailA6 : List Nat :=
  packMSB (encodeCode prefixP6A ++ encodeInstr .add)

def addTailD : List Nat :=
  packMSB (encodeCode prefixP4D ++ encodeInstr .add)

/-- R79-1 (A, 4-instr prefix): the guarded decoder admits exactly
    ONE length from the `.add`-tail bytes: 29, the longer reading.
    The shorter reading (25) is killed by the trailing-zero guard
    alone -- the tail `0100` is non-zero. -/
theorem addTailA_sweep :
    (List.range 33).filterMap
      (fun n => (decodeBounded addTailA n).map (fun c => (n, c.length)))
      = [(29, 5)] := by decide

/-- R79-1: the shorter reading is `none`, by the guard. -/
theorem addTailA_25_none :
    decodeBounded addTailA 25 = none := by decide

/-- R79-1: the longer reading is the prefix plus `.add`. -/
theorem addTailA_29 :
    decodeBounded addTailA 29 = some (prefixP4A ++ [.add]) := by decide

/-- R79-1: the longer reading RUNS to 3, while the (rejected)
    shorter reading would trap on the final stack [2, 1]. The
    first non-zero phantom tail whose surviving reading runs. -/
theorem addTailA_runs :
    run 8 4 [] prefixP4A = .inl (.error .badFinalStack) ∧
    run 8 5 [] (prefixP4A ++ [.add]) = .inl (.ok (.int 3)) := by
  constructor <;> rfl

/-- R79-1: depth 2, admitted by the depth gate. -/
theorem addTailA_depth :
    codeDepth (prefixP4A ++ [.add]) = 2 ∧
    codeDepthAdmits (prefixP4A ++ [.add]) = true := by decide

/-- R79-1 (counterfactual): WITHOUT the trailing-zero guard the
    SAME bytes admit BOTH readings -- shorter traps, longer runs
    to 3. A (trap, run) same-bytes pair, the direction no earlier
    round produced. The guard is load-bearing. -/
theorem addTailA_NG_pair :
    decodeBoundedNG addTailA 25 = some prefixP4A ∧
    decodeBoundedNG addTailA 29 = some (prefixP4A ++ [.add]) := by decide

/-- R79-1 (A, 6-instr prefix): same shape, second instance. -/
theorem addTailA6_sweep :
    (List.range 41).filterMap
      (fun n => (decodeBounded addTailA6 n).map (fun c => (n, c.length)))
      = [(40, 7)] := by decide

theorem addTailA6_36_none :
    decodeBounded addTailA6 36 = none := by decide

theorem addTailA6_40 :
    decodeBounded addTailA6 40 = some (prefixP6A ++ [.add]) := by decide

theorem addTailA6_runs :
    run 8 6 [] prefixP6A = .inl (.error .badFinalStack) ∧
    run 8 7 [] (prefixP6A ++ [.add]) = .inl (.ok (.int 4)) := by
  constructor <;> rfl

theorem addTailA6_NG_pair :
    decodeBoundedNG addTailA6 36 = some prefixP6A ∧
    decodeBoundedNG addTailA6 40 = some (prefixP6A ++ [.add]) := by decide

/-- R79-1 (D, 4-instr prefix): same shape, third instance (28 bits
    ++ `.add` = exactly 32 bits, no padding). -/
theorem addTailD_sweep :
    (List.range 33).filterMap
      (fun n => (decodeBounded addTailD n).map (fun c => (n, c.length)))
      = [(32, 5)] := by decide

theorem addTailD_28_none :
    decodeBounded addTailD 28 = none := by decide

theorem addTailD_32 :
    decodeBounded addTailD 32 = some (prefixP4D ++ [.add]) := by decide

theorem addTailD_runs :
    run 8 4 [] prefixP4D = .inl (.error .badFinalStack) ∧
    run 8 5 [] (prefixP4D ++ [.add]) = .inl (.ok (.int 6)) := by
  constructor <;> rfl

theorem addTailD_NG_pair :
    decodeBoundedNG addTailD 28 = some prefixP4D ∧
    decodeBoundedNG addTailD 32 = some (prefixP4D ++ [.add]) := by decide

/-- R79-2 (C-prefix, L=7, L mod 8 = 7): the +1-byte repack
    (prefix ++ one `.pushNat 0`, 2 bytes) admits only ONE length,
    12. The R78-3 construction (append one zero byte) does not
    produce a pair here. -/
theorem cPrefix1_2byte :
    (List.range 17).filterMap
      (fun n =>
        (decodeBounded
          (packMSB (encodeCode (codeC84.take 1) ++ List.replicate 5 false)) n).map
          (fun c => (n, c.length)))
      = [(12, 2)] := by decide

/-- R79-2: the pair (17, 22) needs +2 bytes (prefix ++ two
    `.pushNat 0`, 3 bytes). -/
theorem cPrefix1_3byte :
    (List.range 25).filterMap
      (fun n =>
        (decodeBounded
          (packMSB (encodeCode (codeC84.take 1) ++ List.replicate 10 false)) n).map
          (fun c => (n, c.length)))
      = [(17, 3), (22, 4)] := by decide

/-- R79-2: the two programs of the 3-byte form, exactly. -/
theorem cPrefix1_17_22 :
    decodeBounded
        (packMSB (encodeCode (codeC84.take 1) ++ List.replicate 10 false)) 17
      = some (codeC84.take 1 ++ [.pushNat 0, .pushNat 0]) ∧
    decodeBounded
        (packMSB (encodeCode (codeC84.take 1) ++ List.replicate 10 false)) 22
      = some (codeC84.take 1 ++ [.pushNat 0, .pushNat 0, .pushNat 0]) := by decide

/-- R79-2 (C-prefix, L=47, L mod 8 = 7): the +1-byte repack
    (prefix ++ one `.pushNat 0`, 7 bytes) admits only ONE length,
    52. -/
theorem cPrefix8_7byte :
    (List.range 57).filterMap
      (fun n =>
        (decodeBounded
          (packMSB (encodeCode (codeC84.take 8) ++ List.replicate 5 false)) n).map
          (fun c => (n, c.length)))
      = [(52, 9)] := by decide

/-- R79-2: the pair (57, 62) needs +2 bytes (prefix ++ two
    `.pushNat 0`, 8 bytes). -/
theorem cPrefix8_8byte :
    (List.range 65).filterMap
      (fun n =>
        (decodeBounded
          (packMSB (encodeCode (codeC84.take 8) ++ List.replicate 10 false)) n).map
          (fun c => (n, c.length)))
      = [(57, 10), (62, 11)] := by decide

/-- R79-2: the two programs of the 8-byte form, exactly; both trap
    on the final stack. -/
theorem cPrefix8_57_62 :
    decodeBounded
        (packMSB (encodeCode (codeC84.take 8) ++ List.replicate 10 false)) 57
      = some (codeC84.take 8 ++ [.pushNat 0, .pushNat 0]) ∧
    decodeBounded
        (packMSB (encodeCode (codeC84.take 8) ++ List.replicate 10 false)) 62
      = some (codeC84.take 8 ++ [.pushNat 0, .pushNat 0, .pushNat 0]) ∧
    run 8 10 [] (codeC84.take 8 ++ [.pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack) ∧
    run 8 11 [] (codeC84.take 8 ++ [.pushNat 0, .pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack) := by
  refine ⟨by decide, by decide, by rfl, by rfl⟩

/-- Summary: the trailing-zero guard is what keeps non-zero phantom
    tails unambiguous (R79-1); without it the `.add` tail yields a
    (trap, run) pair. R78-3's one-extra-byte construction fails to
    give a pair for C-prefixes with L mod 8 = 7 (R79-2). -/
theorem addTail79 :
    (List.range 33).filterMap
      (fun n => (decodeBounded addTailA n).map (fun c => (n, c.length)))
      = [(29, 5)] ∧
    decodeBounded addTailA 25 = none ∧
    decodeBoundedNG addTailA 25 = some prefixP4A ∧
    decodeBoundedNG addTailA 29 = some (prefixP4A ++ [.add]) ∧
    run 8 5 [] (prefixP4A ++ [.add]) = .inl (.ok (.int 3)) ∧
    (List.range 17).filterMap
      (fun n =>
        (decodeBounded
          (packMSB (encodeCode (codeC84.take 1) ++ List.replicate 5 false)) n).map
          (fun c => (n, c.length)))
      = [(12, 2)] ∧
    (List.range 25).filterMap
      (fun n =>
        (decodeBounded
          (packMSB (encodeCode (codeC84.take 1) ++ List.replicate 10 false)) n).map
          (fun c => (n, c.length)))
      = [(17, 3), (22, 4)] :=
  ⟨addTailA_sweep, addTailA_25_none, addTailA_NG_pair.1,
    addTailA_NG_pair.2, addTailA_runs.2, cPrefix1_2byte,
    cPrefix1_3byte⟩

/-! ## R79-3: the test-side boundary copy has no byte-range guard -/

/-- C's 11 bytes: hex `14290520a4148290520a40` (dot's QEMU wire form). -/
def cBytes : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64]

/-- A's bytes with the first byte replaced by 276 = 256 + 20:
    out of range, but `byteToBits` only reads `b % 256`. -/
def aliasABytes : List Nat := [276, 41, 5, 32, 164, 20, 130, 144, 82, 0]

/-- A's bytes with the last byte replaced by 256: out of range,
    but unpacks exactly like byte 0. -/
def aliasABytesLast : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 256]

/-- R79-3: out-of-range bytes alias in-range ones at the bit
    level -- `byteToBits` depends only on `b % 256`. -/
theorem alias_byteToBits_276 : byteToBits 276 = byteToBits 20 := by decide

theorem alias_byteToBits_256 : byteToBits 256 = byteToBits 0 := by decide

/-- R79-3: the aliased lists unpack to exactly A's bitstream. -/
theorem alias_unpackBytes_first :
    unpackBytes aliasABytes = unpackBytes aBytes := by decide

theorem alias_unpackBytes_last :
    unpackBytes aliasABytesLast = unpackBytes aBytes := by decide

/-- R79-3: the test-side copy decodes the aliased lists as A
    (73) and as A ++ [.pushNat 0] (78) -- different byte lists,
    same programs. -/
theorem alias_decodeBounded_73 :
    decodeBounded aliasABytes 73 = some codeA73 := by decide

theorem alias_decodeBounded_78 :
    decodeBounded aliasABytes 78 = some (codeA73 ++ [.pushNat 0]) := by decide

theorem alias_decodeBounded_last256_73 :
    decodeBounded aliasABytesLast 73 = some codeA73 := by decide

/-- R79-3: the aliased list decodes at exactly the same lengths
    as A's bytes, at every length -- the copy cannot distinguish
    the two byte lists at all. -/
theorem alias_sweep :
    (List.range 81).filterMap
      (fun n => (decodeBounded aliasABytes n).map (fun c => (n, c.length)))
      = [(73, 13), (78, 14)] := by decide

/-- R79-3: the prototype refuses both aliased lists (guard (ii),
    bytes < 256) -- prototype and copy disagree on out-of-range
    input. -/
theorem alias_decodeWire_refuses :
    AxiomProofs.WireBoundary.decodeWire 73 aliasABytes = none ∧
    AxiomProofs.WireBoundary.decodeWire 73 aliasABytesLast = none := by
  exact ⟨by decide, by decide⟩

/-! ## R79-4: the receiver-recompile comparison does not determine n -/

/-- R79-4: C's bytes are accepted at n=84 and REFUSED at n=88
    (the wire-length declaration) -- the same bytes, two verdicts,
    decided by the declaration alone. -/
theorem recv_C_contrast :
    AxiomProofs.ReceiverRecompile.receiverAccept 84 cBytes = true ∧
    AxiomProofs.ReceiverRecompile.receiverAccept 88 cBytes = false := by
  exact ⟨by decide, by decide⟩

/-- R79-4: n=89 is refused too (byte-count rule: 89 bits need 12
    bytes, only 11 given) -- no phantom reading rescues the C form. -/
theorem recv_C89 :
    AxiomProofs.ReceiverRecompile.receiverAccept 89 cBytes = false := by decide

/-- R79-4: the R79-1 `.add`-tail bytes through the receiver
    comparison: only the longer (running) reading is accepted. -/
theorem recv_addTailA :
    AxiomProofs.ReceiverRecompile.receiverAccept 29 addTailA = true ∧
    AxiomProofs.ReceiverRecompile.receiverAccept 25 addTailA = false := by
  exact ⟨by decide, by decide⟩

/-- R79-4: A 73/78 both accepted by the receiver comparison
    (re-pin of lane 1 round 98's pins through the import) -- the
    comparison adds no discrimination between the two readings. -/
theorem recv_A73_78 :
    AxiomProofs.ReceiverRecompile.receiverAccept 73 aBytes = true ∧
    AxiomProofs.ReceiverRecompile.receiverAccept 78 aBytes = true := by
  exact ⟨by decide, by decide⟩

/-- Summary: byte aliasing in the copy (R79-3) and the
    receiver's n-dependence on C's bytes (R79-4). -/
theorem addTail79b :
    byteToBits 276 = byteToBits 20 ∧
    decodeBounded aliasABytes 73 = some codeA73 ∧
    decodeBounded aliasABytes 78 = some (codeA73 ++ [.pushNat 0]) ∧
    AxiomProofs.WireBoundary.decodeWire 73 aliasABytes = none ∧
    AxiomProofs.ReceiverRecompile.receiverAccept 84 cBytes = true ∧
    AxiomProofs.ReceiverRecompile.receiverAccept 88 cBytes = false ∧
    AxiomProofs.ReceiverRecompile.receiverAccept 29 addTailA = true ∧
    AxiomProofs.ReceiverRecompile.receiverAccept 25 addTailA = false :=
  ⟨alias_byteToBits_276, alias_decodeBounded_73,
    alias_decodeBounded_78, alias_decodeWire_refuses.1,
    recv_C_contrast.1, recv_C_contrast.2, recv_addTailA.1,
    recv_addTailA.2⟩

#print axioms addTailA_sweep
#print axioms addTailA_25_none
#print axioms addTailA_29
#print axioms addTailA_runs
#print axioms addTailA_depth
#print axioms addTailA_NG_pair
#print axioms addTailA6_sweep
#print axioms addTailA6_36_none
#print axioms addTailA6_40
#print axioms addTailA6_runs
#print axioms addTailA6_NG_pair
#print axioms addTailD_sweep
#print axioms addTailD_28_none
#print axioms addTailD_32
#print axioms addTailD_runs
#print axioms addTailD_NG_pair
#print axioms cPrefix1_2byte
#print axioms cPrefix1_3byte
#print axioms cPrefix1_17_22
#print axioms cPrefix8_7byte
#print axioms cPrefix8_8byte
#print axioms cPrefix8_57_62
#print axioms addTail79
#print axioms alias_byteToBits_276
#print axioms alias_byteToBits_256
#print axioms alias_unpackBytes_first
#print axioms alias_unpackBytes_last
#print axioms alias_decodeBounded_73
#print axioms alias_decodeBounded_78
#print axioms alias_decodeBounded_last256_73
#print axioms alias_sweep
#print axioms alias_decodeWire_refuses
#print axioms recv_C_contrast
#print axioms recv_C89
#print axioms recv_addTailA
#print axioms recv_A73_78
#print axioms addTail79b
