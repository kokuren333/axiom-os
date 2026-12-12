import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry
import AxiomProofs.WireBoundary
import AxiomProofs.ReceiverRecompile

/-! Lane 2 round 85: residue-pair / operator-tail entry chains
    (lane 3 round 80 follow-up).

    Lane 3 round 80 (commit `0c0932c`, t11 seq568) completed the
    R78-3 one-extra-byte construction into a full residue table
    (R80-1: a +1-byte pair exists iff u ∈ {2,3,4,7}) and extended
    the R79-1 non-zero tail to every 4-bit operator tail (R80-2:
    `.sub` / `.mul` / `.lt` run to values, `.eqNat` / `.select`
    trap). Both results stop at the wire / bare-code layer: they
    pin what `decodeBounded` accepts and what `run` does to the
    decoded lists.

    This file is the lane-2 (VM / entry) side: it pins which of
    those decoded programs are *entry-reachable* — i.e. the
    compiler output of some well-typed `Raw` — and what the
    session entry does with them at cap 20:

    * R80-2 `.sub` / `.mul` tails: the longer (29-bit)
      readings decode to `prefixP4A ++ [.op]`, which *is* the
      product compiler's output for the Raw `(1+1)-1` /
      `(1+1)*1`. The cap-20 entry admits each and runs it to
      1 / 2. The shorter (25-bit) reading is refused by the
      trailing-zero guard, so no Raw / entry judgment ever runs
      on it.
    * R80-2 `.lt` tail: the longer reading decodes to
      `prefixP4A ++ [.lt]`, the compiler's output for the
      well-typed bool Raw `(1+1)<1` — but the product entry
      `sessionBootRawAt` fixes the expected type to `.int`
      (`src/AxiomVM/SessionEntry.lean:186`), so it refuses
      the bool Raw (`none`). The bare program still runs to
      `.bool false`. Entry admission is type-gated, not only
      weight-gated; whether the entry *should* admit bool
      programs is an open design question, not decided here.
    * R80-2 `.eqNat` tail: the decoded program
      `prefixP4A ++ [.eqNat]` traps `.typeMismatch` bare, and
      the corresponding Raw `(1+1) =ₙ 1` is ill-typed
      (`checkClosedWeighted` is `none`): ints, not nats. No
      well-typed Raw compiles to it.
    * R80-2 `.select` tail: `Raw` has no `.select`
      constructor, so no Raw compiles to
      `prefixP4A ++ [.select]` by construction of `compile`
      (this is a reading of the `Raw` / `compile` definitions,
      not a proved non-surjectivity theorem — the general claim
      "no Raw compiles to this list" stays unproved, as with
      the A78 caveat in round 84). The decoded program traps
      `.stackUnderflow` bare.
    * R80-1 u=2 pair: both readings (19 / 24 bits) decode via
      the product boundary `decodeWire`, both trap
      `.badFinalStack` bare, and the natural Raw candidate
      `(1+1)` compiles to `[pushInt 1, pushInt 1, add]` — not
      to either reading. The pair is ambiguous in decoding and
      inert at the entry (no Raw reaches the entry through
      either reading); the general non-surjectivity claim stays
      unproved.

    Scope: host-side Lean checks only. Comparison model only; no
    `src/` change, no verifier or trust-boundary change. No
    `sorry` / `admit`.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.WireBoundary
open AxiomProofs.ReceiverRecompile

set_option maxRecDepth 10000

/-- A-prefix after 4 instructions (25 bits): final stack [2, 1].
    Verbatim from lane 3 round 80's `prefixP4A`. -/
def prefixP4A85 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1]

/-- C (8 ones), left-nested: 15 instructions, 84 bits, value 8.
    Verbatim from lane 3 round 80's `codeC84` (same list as round
    84's `codeOnes8e`). -/
def codeC85 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- `(1+1)-1`: the Raw behind the `.sub` tail program. -/
def rawSub85 : Raw :=
  .sub (.add (.litInt 1) (.litInt 1)) (.litInt 1)

/-- `(1+1)*1`: the Raw behind the `.mul` tail program. -/
def rawMul85 : Raw :=
  .mul (.add (.litInt 1) (.litInt 1)) (.litInt 1)

/-- `(1+1)<1`: the Raw behind the `.lt` tail program. -/
def rawLt85 : Raw :=
  .lt (.add (.litInt 1) (.litInt 1)) (.litInt 1)

/-- `(1+1)`: the natural Raw candidate for the u=2 pair readings
    (it compiles to something else — see §2). -/
def rawAdd11 : Raw :=
  .add (.litInt 1) (.litInt 1)

/-- Pad a bit chunk to 8 bits with trailing zeros (MSB-first).
    Verbatim copy of lane 3 round 80's `pad8`. -/
def pad8_85 (bits : List Bool) : List Bool :=
  bits ++ List.replicate (8 - bits.length) false

/-- One byte from an MSB-first bit chunk. Verbatim copy of lane 3
    round 80's `bitsToByte`. -/
def bitsToByte85 (bits : List Bool) : Nat :=
  (pad8_85 bits).foldl (fun acc b => acc * 2 + (if b then 1 else 0)) 0

/-- Pack a bitstream MSB-first into bytes. Verbatim copy of lane 3
    round 80's `packMSBGo` / `packMSB`. -/
def packMSBGo85 : Nat → List Bool → List Nat
  | _, [] => []
  | 0, _ => []
  | n + 1, bits => bitsToByte85 (bits.take 8) :: packMSBGo85 n (bits.drop 8)

/-- MSB-first byte packing of a bitstream. -/
def packMSB85 (bits : List Bool) : List Nat :=
  packMSBGo85 ((bits.length + 7) / 8 + 1) bits

/-- The operator-tail byte lists: prefix bits ++ the 4-bit
    operator tag, packed MSB-first (same construction as lane 3
    round 80's `tailSubBytes` etc.). -/
def tailSubBytes85 : List Nat :=
  packMSB85 (encodeCode prefixP4A85 ++ encodeInstr .sub)

def tailMulBytes85 : List Nat :=
  packMSB85 (encodeCode prefixP4A85 ++ encodeInstr .mul)

def tailLtBytes85 : List Nat :=
  packMSB85 (encodeCode prefixP4A85 ++ encodeInstr .lt)

def tailEqNatBytes85 : List Nat :=
  packMSB85 (encodeCode prefixP4A85 ++ encodeInstr .eqNat)

def tailSelectBytes85 : List Nat :=
  packMSB85 (encodeCode prefixP4A85 ++ encodeInstr .select)

/-- u=2 (L=14, B0=2): +1 byte (3 bytes, 10 zero bits appended).
    Same construction as lane 3 round 80's `repack_u2_1`. -/
def repackU2_85 : List Nat :=
  packMSB85 (encodeCode (codeC85.take 2) ++ List.replicate 10 false)

/-! ## §1. R80-2: operator tails at the entry -/

/-- The 29-bit readings decode (product boundary) to the
    prefix plus the operator; the 25-bit readings are refused. -/
theorem wire_tail29 :
    decodeWire 29 tailSubBytes85 = some (prefixP4A85 ++ [.sub]) ∧
    decodeWire 29 tailMulBytes85 = some (prefixP4A85 ++ [.mul]) ∧
    decodeWire 29 tailLtBytes85 = some (prefixP4A85 ++ [.lt]) ∧
    decodeWire 29 tailEqNatBytes85 = some (prefixP4A85 ++ [.eqNat]) ∧
    decodeWire 29 tailSelectBytes85 = some (prefixP4A85 ++ [.select]) ∧
    decodeWire 25 tailSubBytes85 = none ∧
    decodeWire 25 tailMulBytes85 = none ∧
    decodeWire 25 tailLtBytes85 = none ∧
    decodeWire 25 tailEqNatBytes85 = none ∧
    decodeWire 25 tailSelectBytes85 = none := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- The `.sub` / `.mul` / `.lt` tail programs are the product
    compiler's output for their Raws (pinned, not trusted
    handwriting). -/
theorem compile_link_tails :
    (checkClosedWeighted 20 .int rawSub85).bind compile
      = some (prefixP4A85 ++ [.sub]) ∧
    (checkClosedWeighted 20 .int rawMul85).bind compile
      = some (prefixP4A85 ++ [.mul]) ∧
    (checkClosedWeighted 20 .bool rawLt85).bind compile
      = some (prefixP4A85 ++ [.lt]) := by
  exact ⟨by decide, by decide, by decide⟩

/-- The cap-20 entry admits both int Raws and runs them to
    1 / 2. -/
theorem entry_tails_admit_run :
    (sessionBootRawAt 20 rawSub85).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawSub85).map (fun p => p.1.finished))
      = some [(1, [.int 1])] ∧
    (sessionBootRawAt 20 rawMul85).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawMul85).map (fun p => p.1.finished))
      = some [(1, [.int 2])] := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The `.lt` Raw is well-typed (bool) and its program is the
    compiler's output — but the product entry fixes the expected
    type to `.int`, so it refuses the Raw. The bare program
    still runs to `.bool false`. -/
theorem entry_lt_refused_by_type :
    sessionBootRawAt 20 rawLt85 = none ∧
    run 8 5 [] (prefixP4A85 ++ [.lt]) = .inl (.ok (.bool false)) := by
  exact ⟨by decide, by rfl⟩

/-- The `.eqNat` Raw is ill-typed: `.eqNat` needs nats, the
    addends are ints, so the checker refuses it at either result
    type. No well-typed Raw of this shape compiles to the
    `.eqNat` tail program. -/
theorem eqNat_raw_ill_typed :
    checkClosedWeighted 20 .bool
        (.eqNat (.add (.litInt 1) (.litInt 1)) (.litInt 1))
      = none ∧
    checkClosedWeighted 20 .int
        (.eqNat (.add (.litInt 1) (.litInt 1)) (.litInt 1))
      = none := by
  exact ⟨by decide, by decide⟩

/-- The bare `.eqNat` / `.select` tail programs trap, as lane 3
    pinned (re-checked through this file's own byte lists). -/
theorem tails_trap_bare :
    run 8 5 [] (prefixP4A85 ++ [.eqNat])
      = .inl (.error .typeMismatch) ∧
    run 8 5 [] (prefixP4A85 ++ [.select])
      = .inl (.error .stackUnderflow) ∧
    run 8 4 [] prefixP4A85 = .inl (.error .badFinalStack) := by
  exact ⟨by rfl, by rfl, by rfl⟩

/-! ## §2. R80-1: the u=2 residue pair at the entry -/

/-- Both readings of the u=2 pair decode via the product boundary. -/
theorem wire_u2_pair :
    decodeWire 19 repackU2_85
      = some (codeC85.take 2 ++ [.pushNat 0]) ∧
    decodeWire 24 repackU2_85
      = some (codeC85.take 2 ++ [.pushNat 0, .pushNat 0]) ∧
    receiverAccept 19 repackU2_85 = true ∧
    receiverAccept 24 repackU2_85 = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Both readings trap on the final stack when run bare
    (lane 3's `u2_pair_runs`, re-checked here). -/
theorem u2_pair_traps_bare :
    run 8 3 [] (codeC85.take 2 ++ [.pushNat 0])
      = .inl (.error .badFinalStack) ∧
    run 8 4 [] (codeC85.take 2 ++ [.pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack) := by
  constructor <;> rfl

/-- The natural Raw candidate `(1+1)` compiles to
    `[pushInt 1, pushInt 1, add]` — not to either reading of the
    pair. (The general claim "no Raw compiles to either reading"
    stays unproved; this pins the candidate that could be
    mistaken for one.) -/
theorem u2_pair_not_add11 :
    (checkClosedWeighted 20 .int rawAdd11).bind compile
      = some [.pushInt 1, .pushInt 1, .add] ∧
    (checkClosedWeighted 20 .int rawAdd11).bind compile
      ≠ some (codeC85.take 2 ++ [.pushNat 0]) ∧
    (checkClosedWeighted 20 .int rawAdd11).bind compile
      ≠ some (codeC85.take 2 ++ [.pushNat 0, .pushNat 0]) := by
  exact ⟨by decide, by decide, by decide⟩

/-! ## §3. The chain, as single theorems -/

/-- The `.sub` tail's full chain: wire → code → Raw → entry
    admission and value 1. (`.mul` / `.lt` are the same shape;
    see `entry_tails_admit_run`.) -/
theorem entry_chain_tailSub :
    decodeWire 29 tailSubBytes85 = some (prefixP4A85 ++ [.sub]) ∧
    (checkClosedWeighted 20 .int rawSub85).bind compile
      = some (prefixP4A85 ++ [.sub]) ∧
    (sessionBootRawAt 20 rawSub85).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawSub85).map (fun p => p.1.finished))
      = some [(1, [.int 1])] ∧
    decodeWire 25 tailSubBytes85 = none := by
  exact ⟨wire_tail29.1, compile_link_tails.1, by decide, by decide,
    wire_tail29.2.2.2.2.2.1⟩

/-- The u=2 pair's entry-side record: both readings decode, both
    trap bare, neither is the `(1+1)` compile output. -/
theorem entry_chain_u2_pair :
    decodeWire 19 repackU2_85
      = some (codeC85.take 2 ++ [.pushNat 0]) ∧
    decodeWire 24 repackU2_85
      = some (codeC85.take 2 ++ [.pushNat 0, .pushNat 0]) ∧
    run 8 3 [] (codeC85.take 2 ++ [.pushNat 0])
      = .inl (.error .badFinalStack) ∧
    run 8 4 [] (codeC85.take 2 ++ [.pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack) ∧
    (checkClosedWeighted 20 .int rawAdd11).bind compile
      ≠ some (codeC85.take 2 ++ [.pushNat 0]) ∧
    (checkClosedWeighted 20 .int rawAdd11).bind compile
      ≠ some (codeC85.take 2 ++ [.pushNat 0, .pushNat 0]) := by
  exact ⟨wire_u2_pair.1, wire_u2_pair.2.1, u2_pair_traps_bare.1,
    u2_pair_traps_bare.2, u2_pair_not_add11.2.1,
    u2_pair_not_add11.2.2⟩

/-- Summary: residue-pair / operator-tail entry chains. -/
theorem residuePairEntry85 :
    (decodeWire 29 tailSubBytes85 = some (prefixP4A85 ++ [.sub]) ∧
    (checkClosedWeighted 20 .int rawSub85).bind compile
      = some (prefixP4A85 ++ [.sub]) ∧
    (sessionBootRawAt 20 rawSub85).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawSub85).map (fun p => p.1.finished))
      = some [(1, [.int 1])] ∧
    decodeWire 25 tailSubBytes85 = none) ∧
    ((sessionBootRawAt 20 rawMul85).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawMul85).map (fun p => p.1.finished))
      = some [(1, [.int 2])]) ∧
    (sessionBootRawAt 20 rawLt85 = none ∧
    run 8 5 [] (prefixP4A85 ++ [.lt]) = .inl (.ok (.bool false))) ∧
    (checkClosedWeighted 20 .bool
        (.eqNat (.add (.litInt 1) (.litInt 1)) (.litInt 1))
      = none) ∧
    (decodeWire 19 repackU2_85
      = some (codeC85.take 2 ++ [.pushNat 0]) ∧
    decodeWire 24 repackU2_85
      = some (codeC85.take 2 ++ [.pushNat 0, .pushNat 0]) ∧
    run 8 3 [] (codeC85.take 2 ++ [.pushNat 0])
      = .inl (.error .badFinalStack) ∧
    run 8 4 [] (codeC85.take 2 ++ [.pushNat 0, .pushNat 0])
      = .inl (.error .badFinalStack)) :=
  ⟨entry_chain_tailSub,
    ⟨entry_tails_admit_run.2.2.1, entry_tails_admit_run.2.2.2⟩,
    entry_lt_refused_by_type,
    eqNat_raw_ill_typed.1,
    ⟨entry_chain_u2_pair.1, entry_chain_u2_pair.2.1,
      entry_chain_u2_pair.2.2.1, entry_chain_u2_pair.2.2.2.1⟩⟩

#print axioms residuePairEntry85
