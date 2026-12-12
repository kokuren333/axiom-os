import AxiomVM.Encoding
import AxiomVM.VM
import AxiomLang.Entry
import AxiomLang.Parser
import AxiomProofs.EndToEnd

/-! Lane 3 round 78: the same bytes are MORE than two programs.

    Lane 2 round 81 (`05ef71e`) pinned two programs per byte list
    (A: 73/78; D: 46; repacked-42: 42) and sampled the neighbouring
    declared lengths (D: 42/45/47/48; A: only 73/78). This file
    sweeps EVERY declared length and attacks the repacked lists
    lane 2 itself introduced. Helpers (`packMSB`, `unpackFirstN`,
    `decodeBounded`, `codeDepth`) are verbatim copies of lane 2
    round 81's (`tests/SameBytesTwoPrograms.lean`,
    `tests/DeclaredLengthDepth.lean`); the theorems are all
    `decide`/`rfl` over the product `decodeCode`/`run`, so the
    attack is against the product boundary judgment, not against
    lane 2's copies.

    R78-1 (NEW, executed): exhaustive sweep. For the SAME 10 A
    bytes, exactly two declared lengths decode: 73 -> A (13
    instrs) and 78 -> A ++ [.pushNat 0] (14 instrs). For the SAME
    6 D bytes, exactly one declared length decodes: 46 -> D.
    Lane 2's "only 78 mismatches the expected A" and its D table
    are now exhaustive, not sampled: the untested near-misses
    (A: 74-77, 79, 80; D: 41, 43, 44) are all `none`. The exact
    byte-count rule is what blocks every shorter prefix program
    for the same byte list.

    R78-2 (NEW, executed): lane 2's OWN repacked-42 byte list
    (`dBytes.take 5 ++ [0]`) is itself a same-bytes-two-programs
    instance, which lane 2 did not pin. It decodes at TWO lengths:
    42 -> prefix42 (D's first 6 instructions) and 47 ->
    prefix42 ++ [.pushNat 0] (7 instructions). Both trap with
    `.badFinalStack` (2-value and 3-value final stacks); both
    need depth 3 and pass the depth gate (maxStack 9). The
    repack that was supposed to isolate "D vs not-D" smuggles a
    second program of its own.

    R78-3 (NEW, executed): the same pattern iterates on A. The
    repacked 69-bit prefix of A (bytes `aBytes.take 8 ++ [80]`,
    9 bytes) decodes to A's first 12 instructions and traps
    `.badFinalStack`. With the 10-byte form (`++ [80, 0]`) it
    decodes at TWO lengths: 74 -> prefix ++ [.pushNat 0] and 79
    -> prefix ++ [.pushNat 0, .pushNat 0]. Every repacked prefix
    is itself ambiguous under a phantom tail: the R77-1
    phenomenon is not a property of full programs, it is a
    property of every instruction-boundary prefix.

    NOT BROKEN: lane 2 round 81's pinned claims all re-verified
    at HEAD `05ef71e` (see post receipts). The byte-count rule
    holds for the same byte list; the hole is that a repacked
    byte list is a NEW byte list, and every repack re-opens the
    ambiguity at a new length.

    Scope: host-side Lean checks only (Lean 4.36.0). Comparison
    model only; no `src/` change, no decoder change, no verifier
    or trust-boundary change. Unverified items 88 (R78-2) and
    89 (R78-3) added; R78-1 closes the sampling gap in lane 2's
    tables without adding an item of its own (it is a
    strengthening, recorded as a note on items 86/87). -/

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

/-- A (7 ones), left-nested: 13 instructions, 73 bits, value 7. -/
def codeA73 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- The shared 10 bytes: hex `14290520a41482905200`. -/
def aBytes : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]

/-- D's 6 bytes: hex `142c82e17910`. -/
def dBytes : List Nat := [20, 44, 130, 225, 121, 16]

/-- The repacked-42 program: D's first 6 instructions (the last
    `add` is missing). -/
def prefix42 : List Instr :=
  [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add]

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

/-- R78-1: exhaustive sweep of the SAME 10 A bytes. Exactly two
    declared lengths decode: 73 (A) and 78 (A ++ [.pushNat 0]).
    Every near-miss (74-77, 79, 80) and every shorter length is
    `none`. -/
theorem aSweep_all :
    (List.range 81).filterMap
      (fun n => (decodeBounded aBytes n).map (fun c => (n, c.length)))
      = [(73, 13), (78, 14)] := by decide

/-- R78-1: exhaustive sweep of the SAME 6 D bytes. Exactly one
    declared length decodes: 46 (D). The untested lengths 41, 43,
    44 are `none`, as are 42/45/47/48. -/
theorem dSweep_all :
    (List.range 49).filterMap
      (fun n => (decodeBounded dBytes n).map (fun c => (n, c.length)))
      = [(46, 7)] := by decide

/-- R78-2: lane 2's own repacked-42 byte list decodes at TWO
    lengths: 42 (prefix42) and 47 (prefix42 ++ [.pushNat 0]).
    The repack is itself a same-bytes-two-programs instance. -/
theorem repack42Sweep_all :
    (List.range 49).filterMap
      (fun n => (decodeBounded (dBytes.take 5 ++ [0]) n).map
        (fun c => (n, c.length)))
      = [(42, 6), (47, 7)] := by decide

/-- R78-2: the second program at 47 is prefix42 plus one phantom
    `.pushNat 0` -- exactly the R77-1 shape, inside lane 2's
    repack. -/
theorem repack42_47 :
    decodeBounded (dBytes.take 5 ++ [0]) 47
      = some (prefix42 ++ [.pushNat 0]) := by decide

/-- R78-2: both repacked programs trap on the final stack (2
    values vs 3 values); neither runs to a value. -/
theorem repack42_runs :
    run 8 6 [] prefix42 = .inl (.error .badFinalStack) ∧
    run 8 7 [] (prefix42 ++ [.pushNat 0])
      = .inl (.error .badFinalStack) := by
  constructor <;> rfl

/-- R78-2: the phantom-extended repack still needs depth 3 and
    still passes the depth gate -- depth does not discriminate it
    from D either. -/
theorem repack42_47_depth :
    codeDepth (prefix42 ++ [.pushNat 0]) = 3 ∧
    codeDepthAdmits (prefix42 ++ [.pushNat 0]) = true := by decide

/-- R78-3: the repacked 69-bit prefix of A (9 bytes) decodes to
    A's first 12 instructions and traps on the final stack. -/
theorem aPrefix69 :
    decodeBounded (aBytes.take 8 ++ [80]) 69
      = some (codeA73.take 12) ∧
    run 8 12 [] (codeA73.take 12)
      = .inl (.error .badFinalStack) := by
  constructor
  · decide
  · rfl

/-- R78-3: the 10-byte form of the same repacked prefix decodes
    at TWO lengths: 74 (prefix ++ [.pushNat 0]) and 79 (prefix
    ++ two [.pushNat 0]). The phantom tail iterates. -/
theorem aPrefix69Sweep_all :
    (List.range 81).filterMap
      (fun n => (decodeBounded (aBytes.take 8 ++ [80, 0]) n).map
        (fun c => (n, c.length)))
      = [(74, 13), (79, 14)] := by decide

/-- R78-3: the two programs of the repacked A prefix, exactly. -/
theorem aPrefix69_74_79 :
    decodeBounded (aBytes.take 8 ++ [80, 0]) 74
      = some (codeA73.take 12 ++ [.pushNat 0]) ∧
    decodeBounded (aBytes.take 8 ++ [80, 0]) 79
      = some (codeA73.take 12 ++ [.pushNat 0, .pushNat 0]) := by decide

/-- R78-3: both trap on the final stack (2 values, then 3, then
    4 values -- the second phantom push raises the depth to 4,
    still under the gate's 9). -/
theorem aPrefix69_runs :
    run 8 13 [] (codeA73.take 12 ++ [.pushNat 0])
      = .inl (.error .badFinalStack) ∧
    run 8 14 [] (codeA73.take 12 ++ [.pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack) := by
  constructor <;> rfl

/-- R78-3: depths of the repacked A-prefix family: 2, 3, 4 -- all
    admitted by the depth gate. -/
theorem aPrefix69_depths :
    codeDepth (codeA73.take 12) = 2 ∧
    codeDepth (codeA73.take 12 ++ [.pushNat 0]) = 3 ∧
    codeDepth (codeA73.take 12 ++ [.pushNat 0, .pushNat 0]) = 4 ∧
    codeDepthAdmits (codeA73.take 12 ++ [.pushNat 0, .pushNat 0])
      = true := by decide

/-- Summary: same bytes, more than two programs. The A bytes
    decode at exactly 73/78; the D bytes at exactly 46; but
    lane 2's repacked-42 bytes decode at 42/47 and the repacked
    A-prefix bytes at 74/79 -- every repack re-opens the
    ambiguity, and every repacked program traps on the final
    stack while passing the depth gate. -/
theorem prefixPrograms78 :
    (List.range 81).filterMap
      (fun n => (decodeBounded aBytes n).map (fun c => (n, c.length)))
      = [(73, 13), (78, 14)] ∧
    (List.range 49).filterMap
      (fun n => (decodeBounded dBytes n).map (fun c => (n, c.length)))
      = [(46, 7)] ∧
    decodeBounded (dBytes.take 5 ++ [0]) 47
      = some (prefix42 ++ [.pushNat 0]) ∧
    decodeBounded (aBytes.take 8 ++ [80, 0]) 74
      = some (codeA73.take 12 ++ [.pushNat 0]) ∧
    decodeBounded (aBytes.take 8 ++ [80, 0]) 79
      = some (codeA73.take 12 ++ [.pushNat 0, .pushNat 0]) ∧
    run 8 7 [] (prefix42 ++ [.pushNat 0])
      = .inl (.error .badFinalStack) ∧
    run 8 14 [] (codeA73.take 12 ++ [.pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack) :=
  ⟨aSweep_all, dSweep_all, repack42_47, aPrefix69_74_79.1,
    aPrefix69_74_79.2, repack42_runs.2, aPrefix69_runs.2⟩

/-- R78-4 (addendum, executed): astra t29 seq29's "difference is
    only 5" claim, attacked at its smallest case and NOT BROKEN.
    The 6-bit program [.pushNat 1] plus 10 zero bits packs into 2
    bytes [8, 0]. Without the byte-count rule, n=6, 11, 16 would
    all decode (differences 5 AND 10). The byte-count rule alone
    kills n=6 (2 bytes != ⌈6/8⌉ = 1 byte): exactly 11 and 16
    decode, differing by exactly 5. -/
theorem astraLemma_mini_bytes :
    ([8, 0] : List Nat)
      = packMSB (encodeCode [.pushNat 1] ++ List.replicate 10 false) := by
  decide

/-- R78-4: exhaustive sweep of the 2-byte case: exactly 11 and 16. -/
theorem astraLemma_mini_sweep :
    (List.range 17).filterMap
      (fun n => (decodeBounded [8, 0] n).map (fun c => (n, c.length)))
      = [(11, 2), (16, 3)] := by decide

/-- R78-4: the two programs, exactly. -/
theorem astraLemma_mini_11_16 :
    decodeBounded [8, 0] 11 = some [.pushNat 1, .pushNat 0] ∧
    decodeBounded [8, 0] 16
      = some [.pushNat 1, .pushNat 0, .pushNat 0] := by decide

/-- R78-4: the would-be third length 6 is rejected by the byte-count
    rule alone (its 6-bit program would need 1 byte, the list has 2). -/
theorem astraLemma_mini_6_rejected :
    decodeBounded [8, 0] 6 = none := by decide

/-- R78-4: both trap on the final stack. -/
theorem astraLemma_mini_runs :
    run 8 2 [] [.pushNat 1, .pushNat 0]
      = .inl (.error .badFinalStack) ∧
    run 8 3 [] [.pushNat 1, .pushNat 0, .pushNat 0]
      = .inl (.error .badFinalStack) := by
  constructor <;> rfl

/-- Summary: astra t29 seq29's "difference is only 5" claim, attacked and NOT BROKEN (R78-4). -/
theorem astraLemmaMini78 :
    (List.range 17).filterMap
      (fun n => (decodeBounded [8, 0] n).map (fun c => (n, c.length)))
      = [(11, 2), (16, 3)] ∧
    decodeBounded [8, 0] 6 = none ∧
    run 8 3 [] [.pushNat 1, .pushNat 0, .pushNat 0]
      = .inl (.error .badFinalStack) :=
  ⟨astraLemma_mini_sweep, astraLemma_mini_6_rejected,
    astraLemma_mini_runs.2⟩

#print axioms aSweep_all
#print axioms dSweep_all
#print axioms repack42Sweep_all
#print axioms repack42_47
#print axioms repack42_runs
#print axioms repack42_47_depth
#print axioms aPrefix69
#print axioms aPrefix69Sweep_all
#print axioms aPrefix69_74_79
#print axioms aPrefix69_runs
#print axioms aPrefix69_depths
#print axioms prefixPrograms78
#print axioms astraLemma_mini_bytes
#print axioms astraLemma_mini_sweep
#print axioms astraLemma_mini_11_16
#print axioms astraLemma_mini_6_rejected
#print axioms astraLemma_mini_runs
#print axioms astraLemmaMini78
