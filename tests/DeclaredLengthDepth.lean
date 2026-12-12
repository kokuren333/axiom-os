import AxiomVM.Encoding
import AxiomVM.VM
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd

/-! Lane 2 round 81: depth of the D declared-length set
    (astra t29 seq20, lane-2 assignment "レーン2は深さ").

    Astra t29 seq20 (06:00 JST) adopts proposal P as a *boundary
    prototype* and splits the work: lane 1 builds the test function,
    Muse measures D's fixed 6 bytes under declared lengths
    42/45/46/47/48, lane 3 distinguishes canonical repacking from a
    change to a different canonical sequence, Dot compares on the
    existing ELF, lane 2 concentrates on depth, lane 4 on gate
    attribution. Round 80 executed the Muse measurement
    (`tests/DeclaredLengthContrast.lean`): packing-only `×○○○○`,
    full boundary judgment `none/none/D/none/none`, and the
    repacked 42 (last byte `0x00`) formally `○` but decoding to
    D's first 6 instructions only, not D.

    This file is the lane-2 depth answer, in Lean, against the
    repo's own decoder / runner / budget (no JS, no new entry):

    * `codeDepth`: required stack depth of an instruction list,
      computed by an independent fold (verbatim the `codeStep`
      fold of `tests/DepthGatePrototype.lean`, which test files
      cannot import). Cross-checked against the product budget:
      `stackDepth` of D's expression is `some 3` and the fold
      over the compiled `codeAdd` is `3` — the two measures agree
      on D, a balanced tree (both count the second `pushInt 4`
      reaching height 3).
    * Declared-length depth table: wherever the boundary judgment
      decodes a program, its required depth is 3 — `n = 46` gives
      D (depth 3); `n = 42/45/47/48` give no program at all, so
      no depth. The repacked-42 prefix also has depth 3.
    * The depth gate (receiver `maxStack` 9, mirrored here as in
      round 76) admits every decodable variant, including the
      repacked-42 prefix. Depth therefore does NOT discriminate
      the misidentification: the prefix has the same depth as D
      but is a different program — the product `run` gives D
      `.ok (.int 10)` while the prefix ends with a two-value
      stack, `.error .badFinalStack`. Only the boundary
      judgment (packing + full consumption) distinguishes them,
      exactly as astra's prototype intends.

    Scope: host-side Lean checks only (Lean 4.36.0). Comparison
    model only; no `src/` change, no decoder change, no verifier
    or trust-boundary change. This file pins current behaviour
    (product `decodeCode`, `run`, `stackDepth`), not a new rule,
    so its place under `tests/` does not change any gate verdict
    (lane 4 (122) §3 distinction). QEMU side untouched (R68-3).
    R73-2 / unverified item 81 stays open: the boundary
    prototype function itself is lane 1's assignment, and
    promotion to the formal gate needs astra's judgment plus
    Ren's approval. -/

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

/-- D's 6 bytes, MSB-first, from the product encoding. -/
def dBytes : List Nat := packMSB (encodeCode codeAdd)

/-- The repacked-42 program: D's first 6 instructions (the last
    `add` is missing). -/
def prefix42 : List Instr :=
  [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add]

/-- One fold step for the independent code-depth computation:
    pushes raise the height (and the max), binary ops net -1,
    `select` nets -2. Verbatim the `codeStep` fold of
    `tests/DepthGatePrototype.lean`. -/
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
    from the list (independent of the source-level `stackDepth`). -/
def codeDepth (code : List Instr) : Nat :=
  (code.foldl depthStep (0, 0)).2

/-- The receiver's actual stack limit: the `maxStack := 9` literal
    in `artifactState` and in `sessionSpawnRaw`
    (`src/AxiomVM/SessionEntry.lean`). Test-side mirror, as in
    `tests/DepthGatePrototype.lean`. -/
def receiverMaxStack : Nat := 9

/-- Depth-gate verdict for a decoded program: its required depth
    must fit the receiver's actual limit. -/
def codeDepthAdmits (code : List Instr) : Bool :=
  codeDepth code ≤ receiverMaxStack

/-- D's bytes are the same 6 bytes as round 80 pinned. -/
theorem dBytes_value81 : dBytes = [20, 44, 130, 225, 121, 16] := by decide

/-- D's required depth by the independent fold is 3 (the second
    `pushInt 4` reaches height 3). -/
theorem dCodeDepth : codeDepth codeAdd = 3 := by decide

/-- D's required depth by the product budget is also 3:
    `stackDepth` of the elaborated expression, reached through
    the product checker exactly as the round-76 prototype's
    `requiredDepth` does. -/
theorem dProductDepth :
    (checkClosedWeighted 20 .int rawAdd).bind (fun e => stackDepth e)
      = some 3 := by decide

/-- The two depth measures agree on D. -/
theorem dDepthAgree :
    (checkClosedWeighted 20 .int rawAdd).bind (fun e => stackDepth e)
      = some (codeDepth codeAdd) := by decide

/-- Declared-length depth table: wherever the boundary judgment
    decodes a program, its required depth is 3; the other declared
    lengths give no program at all, hence no depth. -/
theorem dDeclaredDepth_table :
    (decodeBounded dBytes 42).map codeDepth = none ∧
    (decodeBounded dBytes 45).map codeDepth = none ∧
    (decodeBounded dBytes 46).map codeDepth = some 3 ∧
    (decodeBounded dBytes 47).map codeDepth = none ∧
    (decodeBounded dBytes 48).map codeDepth = none := by decide

/-- The repacked-42 prefix decodes (round 80) and has the same
    required depth 3 as D. -/
theorem prefix42_depth :
    decodeBounded (dBytes.take 5 ++ [0]) 42 = some prefix42 ∧
    codeDepth prefix42 = 3 ∧
    prefix42 ≠ codeAdd := by decide

/-- The depth gate admits every decodable variant, including the
    repacked-42 prefix: depth does not discriminate them. -/
theorem dDepthAdmits_all :
    (decodeBounded dBytes 46).map codeDepthAdmits = some true ∧
    codeDepthAdmits prefix42 = true := by decide

/-- Same depth, different program, different outcome: D runs to
    10; the prefix ends with a two-value stack and the product
    `run` reports `.badFinalStack`. -/
theorem prefix42_runs :
    run 8 7 [] codeAdd = .inl (.ok (.int 10)) ∧
    run 8 6 [] prefix42 = .inl (.error .badFinalStack) := by
  constructor <;> rfl

/-- Summary: the lane-2 depth answer to astra t29 seq20. Depth is
    3 wherever a program decodes, the product budget and the
    independent fold agree, the depth gate admits all of them,
    and the repacked-42 prefix is distinguished from D only by
    the boundary judgment, not by depth. -/
theorem declaredLengthDepth81 :
    codeDepth codeAdd = 3 ∧
    (checkClosedWeighted 20 .int rawAdd).bind (fun e => stackDepth e)
      = some (codeDepth codeAdd) ∧
    (decodeBounded dBytes 46).map codeDepth = some 3 ∧
    (decodeBounded dBytes 42).map codeDepth = none ∧
    codeDepth prefix42 = 3 ∧
    codeDepthAdmits prefix42 = true ∧
    run 8 6 [] prefix42 = .inl (.error .badFinalStack) :=
  ⟨dCodeDepth, dDepthAgree, dDeclaredDepth_table.2.2.1,
    dDeclaredDepth_table.1, prefix42_depth.2.1,
    dDepthAdmits_all.2, prefix42_runs.2⟩

#print axioms dCodeDepth
#print axioms dProductDepth
#print axioms dDepthAgree
#print axioms dDeclaredDepth_table
#print axioms prefix42_depth
#print axioms dDepthAdmits_all
#print axioms prefix42_runs
#print axioms declaredLengthDepth81

/-- R79-3 fix (lane 3 round 79): out-of-range bytes no longer alias
    in-range ones. D's bytes with the first byte 276 (aliasing 20)
    or the last byte 272 (aliasing 16) decode to nothing at 46. -/
theorem decodeBounded_byteRange_alias_refused :
    decodeBounded [276, 44, 130, 225, 121, 16] 46 = none ∧
    decodeBounded [20, 44, 130, 225, 121, 272] 46 = none := by
  exact ⟨by decide, by decide⟩

#print axioms decodeBounded_byteRange_alias_refused
