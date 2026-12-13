import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry
import AxiomProofs.WireBoundary
import AxiomProofs.ReceiverSourceCompare

/-! Lane 2 round 93: the 1-byte overclaim contrast through the
    product entry (astra t11 seq597 follow-up).

    Astra t11 seq597 (post 974) proved, outside the repo, that for
    the same bytes at most one valid length `n` satisfies BOTH
    (1) the canonical decode `decodeWire` and (2) the
    source-match `receiverSourceMatch` (`both_unique`, run
    verbatim by lane 2 round 92: exit 0, `[propext,
    Classical.choice, Quot.sound]`). Its 1-byte contrast pins the
    two checks apart: with Raw `.litInt 2`, cap 3, type `.int`,
    bytes `[22]` (`0x16`),

    | claimed n | (1) decodeWire | (2) source-match |
    | --- | --- | --- |
    | 8 | `some [.pushInt 2]` | `true` |
    | 9 | `none` | `true` |

    The source-match (2) compares with `take n`, so asking for 9
    bits out of an 8-bit wire still returns the same 8 bits and
    matches. Taken alone, (2) accepts the 1-bit overclaim; taken
    alone, (1) is the A78 case (lane 1 round 98 / lane 2 round 84:
    a decode-only acceptance that is a different program). This
    file is the lane-2 (VM / entry) side: it pins the full chain
    **wire bytes -> decoded code -> Raw -> session entry** for the
    minimal 1-byte case, and it pins where the chain *stops* for
    the overclaimed reading:

    * At n = 8 the wire decodes to `[.pushInt 2]`, exactly the
      product compiler's output for `.litInt 2`; the cap-3 entry
      admits it and runs it to 2.
    * At n = 9 the wire decodes to `none`: the byte-count rule
      (`ceil(9/8) = 2` bytes needed, 1 byte present) refuses
      before any code exists, so no Raw is compiled and no entry
      judgment ever runs on the overclaimed reading — even though
      the source-match alone would accept it. The product entry
      therefore never sees the overclaim, not because it checks
      the length, but because the decode fails first.

    This is NOT a phantom-tail case: the length difference here
    is 1, not 5, and no `.pushNat 0` is involved; the refusing
    rule is the byte-count rule alone (lane 4 (124) §2(a): same
    byte count bounds the difference by 7; here the byte counts
    differ, so the rule bites directly). The (3,8) final-byte
    usage pair from the phantom analysis does not apply.

    Scope: host-side Lean checks only. Comparison model only; no
    `src/` change, no verifier or trust-boundary change. The
    general `both_unique` theorem stays astra's, outside the
    repo (re-run verbatim this round at the new HEAD, see the
    round-93 post); this file pins its concrete 1-byte instance
    through the product entry. No `sorry` / `admit`.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.WireBoundary
open AxiomProofs.ReceiverSourceCompare

set_option maxRecDepth 10000

/-! ## §1. Wire layer: 8 decodes, 9 refuses -/

/-- The 8-bit reading decodes to exactly the compiler's output
    for `.litInt 2`. -/
theorem wire_oneByte_8_is_compile_output :
    decodeWire 8 [22] = some [.pushInt 2] := by
  decide

/-- The 9-bit reading decodes to nothing: one byte cannot carry
    9 bits. -/
theorem wire_oneByte_9_none :
    decodeWire 9 [22] = none := by
  decide

/-- The compiler links, pinned (not trusted handwriting): the
    decoded code is the product compiler's output for `.litInt 2`
    at cap 3. -/
theorem compile_link_oneByte :
    (checkClosedWeighted 3 .int (.litInt 2)).bind compile
      = some [.pushInt 2] := by
  decide

/-! ## §2. Source-match layer: both readings match -/

/-- The source-match alone accepts BOTH readings: `take 9` of an
    8-bit wire returns the same 8 bits. This is the overclaim
    astra seq597 exhibits — check (2) alone cannot see it. -/
theorem sourceMatch_oneByte_both_true :
    receiverSourceMatch (.litInt 2) 3 .int 8 [22] = true ∧
    receiverSourceMatch (.litInt 2) 3 .int 9 [22] = true := by
  exact ⟨by decide, by decide⟩

/-! ## §3. Entry layer: the admitted reading runs to 2 -/

/-- The cap-3 entry admits `.litInt 2` and runs it to 2. -/
theorem entry_oneByte_admits_runs :
    (sessionBootRawAt 3 (.litInt 2)).isSome = true ∧
    ((sessionRunRaw 2 16 16 (.litInt 2)).map (fun p => p.1.finished))
      = some [(1, [.int 2])] := by
  constructor <;> decide

/-! ## §4. The chain, as single theorems -/

/-- The 8-bit reading's full chain: wire -> code -> Raw -> entry
    admission and value 2. -/
theorem entry_chain_oneByte_8 :
    decodeWire 8 [22] = some [.pushInt 2] ∧
    (checkClosedWeighted 3 .int (.litInt 2)).bind compile
      = some [.pushInt 2] ∧
    (sessionBootRawAt 3 (.litInt 2)).isSome = true ∧
    ((sessionRunRaw 2 16 16 (.litInt 2)).map (fun p => p.1.finished))
      = some [(1, [.int 2])] := by
  exact ⟨wire_oneByte_8_is_compile_output, compile_link_oneByte,
    by decide, by decide⟩

/-- The 9-bit reading stops at the wire: no code list is decoded,
    so no Raw is compiled and no entry judgment ever runs on it —
    even though the source-match alone returns `true` for it.
    This theorem records the entry-side consequence of the
    byte-count rule; it does not decide the padding / length
    rule (R73-2, item 81). -/
theorem entry_chain_oneByte_9_stops_at_wire :
    decodeWire 9 [22] = none ∧
    receiverSourceMatch (.litInt 2) 3 .int 9 [22] = true := by
  exact ⟨wire_oneByte_9_none, by decide⟩

/-- Summary: the 1-byte overclaim contrast through the product
    entry. -/
theorem sourceMatchOverclaim93 :
    (decodeWire 8 [22] = some [.pushInt 2] ∧
    (checkClosedWeighted 3 .int (.litInt 2)).bind compile
      = some [.pushInt 2] ∧
    (sessionBootRawAt 3 (.litInt 2)).isSome = true ∧
    ((sessionRunRaw 2 16 16 (.litInt 2)).map (fun p => p.1.finished))
      = some [(1, [.int 2])]) ∧
    (decodeWire 9 [22] = none ∧
    receiverSourceMatch (.litInt 2) 3 .int 9 [22] = true) :=
  ⟨entry_chain_oneByte_8, entry_chain_oneByte_9_stops_at_wire⟩

#print axioms sourceMatchOverclaim93

/-! ## §5. The hole is unbounded, the entry never sees any of it
    (lane 2 round 94; lane 3 round 84 R84-2 strengthening, entry side)

    Lane 3 round 84 (R84-2) pins that column (2) alone — the
    source-match — accepts EVERY over-declared length `n = 8..24`
    for bytes `[22]` (`overdeclare_sweep`): the hole is unbounded,
    not +1. This section pins the entry side of the same sweep:
    the decode refuses every `n = 9..24` (the byte-count rule
    bites for all of them — one byte can carry at most 8 bits),
    so no overclaimed reading ever reaches the entry, at any
    length in the sweep. The contrast is therefore not a
    1-bit accident: check (2) alone accepts the whole 9..24
    range, check (1) alone refuses the whole 9..24 range, and
    the product entry admits only the n = 8 reading. -/

/-- The decode refuses every over-declared length in 9..24:
    one byte cannot carry more than 8 bits. -/
theorem wire_oneByte_overdeclare_sweep :
    (List.range 16).map (fun k => decodeWire (9 + k) [22])
      = List.replicate 16 none := by
  decide

/-- The source-match alone accepts every over-declared length
    in 9..24: `take n` of an 8-bit wire returns the same 8 bits
    for every `n ≥ 8`. The hole lane 3 R84-2 pins, entry side. -/
theorem sourceMatch_oneByte_overdeclare_sweep :
    (List.range 16).map
        (fun k => receiverSourceMatch (.litInt 2) 3 .int (9 + k) [22])
      = List.replicate 16 true := by
  decide

/-- Summary: the unbounded-hole contrast through the product
    entry. -/
theorem sourceMatchOverclaimSweep94 :
    ((List.range 16).map (fun k => decodeWire (9 + k) [22])
      = List.replicate 16 none) ∧
    ((List.range 16).map
        (fun k => receiverSourceMatch (.litInt 2) 3 .int (9 + k) [22])
      = List.replicate 16 true) ∧
    (decodeWire 8 [22] = some [.pushInt 2] ∧
    (sessionBootRawAt 3 (.litInt 2)).isSome = true) :=
  ⟨wire_oneByte_overdeclare_sweep,
   sourceMatch_oneByte_overdeclare_sweep,
   wire_oneByte_8_is_compile_output, by decide⟩

#print axioms sourceMatchOverclaimSweep94
