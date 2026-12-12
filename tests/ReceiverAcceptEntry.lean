import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry
import AxiomProofs.WireBoundary
import AxiomProofs.ReceiverRecompile

/-! Lane 2 round 84: wire → session-entry chain (lane 1 round 98
    follow-up).

    Lane 1 round 98 (commit 099beb3, t11 seq559) built the
    receiver-recompile comparison prototype
    (`proofs/AxiomProofs/ReceiverRecompile.lean`): `receiverAccept n
    bytes` decodes with the boundary prototype `decodeWire` and
    requires the recompile to match the first `n` wire bits. Its
    pins cover the wire layer only — no session entry is involved.

    This file is the lane-2 (VM / entry) side of that prototype: it
    pins the full chain **wire bytes → decoded code → Raw → session
    entry** for the canonical A/C contrast, using the product entry
    `sessionBootRawAt` (`src/AxiomVM/SessionEntry.lean`), and it pins
    where the chain *stops* for the two readings the wire layer
    accepts as different programs:

    * C at 84 bits decodes to `codeOnes8`, which is exactly the
      product compiler's output for the Raw `rawOnes8` (weight 23);
      the cap-20 entry refuses that Raw and the cap-23 entry admits
      it and runs it to 8.
    * C's 88-bit zero-padded wire form (the hex dot's QEMU actually
      sends, `14290520a4148290520a40`) decodes to `none`: no code
      list ever reaches the entry, so no Raw / entry judgment runs
      on it. The receiver does not strip padding — who strips
      padding is still unpinned anywhere in the repo (R73-2,
      unverified item 81); this file records the entry-side
      consequence, it does not decide the rule.
    * A at 73 bits decodes to `codeOnes7`, the compiler's output for
      `rawOnes7` (weight 20); the cap-20 entry admits it and runs it
      to 7. A at 78 bits decodes to a *different* program,
      `codeOnes7 ++ [.pushNat 0]`, which has no Raw pinned here and
      traps with `Trap.badFinalStack` when run bare — the two
      accepted readings are two different programs all the way down
      to execution, not two spellings of one entry.

    Scope: host-side Lean checks only. Comparison model only; no
    `src/` change, no verifier or trust-boundary change. The claim
    "no Raw compiles to `codeOnes7 ++ [.pushNat 0]`" stays unproved
    (needs a compile-surjectivity argument, as lane 1 round 90
    notes); the trap pin below is about the bare code list, not
    about any Raw. No `sorry` / `admit`.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.WireBoundary
open AxiomProofs.ReceiverRecompile

set_option maxRecDepth 10000

/-- A: `1+1+1+1+1+1+1`, left-associated (seven ones, six adds). -/
def rawOnes7e : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- C: `1+1+1+1+1+1+1+1`, left-associated (eight ones, seven adds). -/
def rawOnes8e : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- The compiled instruction list for A: 13 instructions. -/
def codeOnes7e : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- The compiled instruction list for C: 15 instructions. -/
def codeOnes8e : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- A's 10-byte wire form (astra's hex `14290520a41482905200`). -/
def aBytes84 : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]

/-- C's 11-byte wire form (astra seq491 / dot's QEMU hex
    `14290520a4148290520a40`). -/
def cBytes84 : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64]

/-! ## §1. Wire layer: the decoded code is the compiler's output -/

/-- A at 73 bits decodes to exactly the compiler's output for
    `rawOnes7e`. -/
theorem wire_A73_is_compile_output :
    decodeWire 73 aBytes84 = some codeOnes7e := by
  decide

/-- A at 78 bits decodes to a different program: A plus one phantom
    `.pushNat 0`. -/
theorem wire_A78_is_phantom_program :
    decodeWire 78 aBytes84 = some (codeOnes7e ++ [.pushNat 0]) := by
  decide

/-- C at 84 bits decodes to exactly the compiler's output for
    `rawOnes8e`. -/
theorem wire_C84_is_compile_output :
    decodeWire 84 cBytes84 = some codeOnes8e := by
  decide

/-- C's 88-bit zero-padded wire form decodes to nothing: the pad is
    not stripped, it breaks the decode. -/
theorem wire_C88_padded_none :
    decodeWire 88 cBytes84 = none := by
  decide

/-- The compiler links, pinned (not trusted handwriting): both code
    lists are the product compiler's output for their Raws. -/
theorem compile_link_A73 :
    (checkClosedWeighted 20 .int rawOnes7e).bind compile
      = some codeOnes7e := by
  decide

theorem compile_link_C84 :
    (checkClosedWeighted 23 .int rawOnes8e).bind compile
      = some codeOnes8e := by
  decide

/-- The receiver-recompile comparison agrees with the boundary at
    the entry-relevant points (lane 1 round 98's pins, re-checked
    through the lane-2 file's own byte lists). -/
theorem receiverAccept_entry_points :
    receiverAccept 73 aBytes84 = true ∧
    receiverAccept 78 aBytes84 = true ∧
    receiverAccept 84 cBytes84 = true ∧
    receiverAccept 88 cBytes84 = false := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-! ## §2. Entry layer: admission and execution follow the Raw -/

/-- The cap-20 entry admits A (weight 20) and runs it to 7. -/
theorem entry_A73_admits_runs :
    (sessionBootRawAt 20 rawOnes7e).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawOnes7e).map (fun p => p.1.finished))
      = some [(1, [.int 7])] := by
  constructor <;> decide

/-- The cap-20 entry refuses C (weight 23); the cap-23 entry admits
    it and runs it to 8. -/
theorem entry_C84_cap_contrast :
    sessionBootRawAt 20 rawOnes8e = none ∧
    (sessionBootRawAt 23 rawOnes8e).isSome = true ∧
    (((sessionBootRawAt 23 rawOnes8e).map (runBootSession 2 16 16)).map
      (fun p => p.1.finished)) = some [(1, [.int 8])] := by
  exact ⟨by decide, by decide, by decide⟩

/-- The 78-bit reading of A's bytes traps when run bare: the final
    stack holds two values (7 and 0), so it is not a value. The
    73-bit reading runs to 7 (§2 above); the two accepted wire
    readings differ in execution, not only in decoding. -/
theorem entry_A78_reading_traps :
    run 8 14 [] (codeOnes7e ++ [.pushNat 0])
      = .inl (.error .badFinalStack) := by
  rfl

/-! ## §3. The chain, as single theorems -/

/-- C's full chain at 84 bits: wire → code → Raw → entry refusal
    at cap 20, admission and value 8 at cap 23. -/
theorem entry_chain_C84 :
    decodeWire 84 cBytes84 = some codeOnes8e ∧
    (checkClosedWeighted 23 .int rawOnes8e).bind compile
      = some codeOnes8e ∧
    sessionBootRawAt 20 rawOnes8e = none ∧
    (sessionBootRawAt 23 rawOnes8e).isSome = true ∧
    (((sessionBootRawAt 23 rawOnes8e).map (runBootSession 2 16 16)).map
      (fun p => p.1.finished)) = some [(1, [.int 8])] := by
  exact ⟨wire_C84_is_compile_output, compile_link_C84,
    by decide, by decide, by decide⟩

/-- C's padded form stops at the wire: no code list is decoded, so
    no Raw is compiled and no entry judgment ever runs on it. The
    padding rule (strip at transport vs reject in the decoder) is
    still undecided (R73-2, item 81) — this theorem records the
    entry-side consequence of the strict reading, it does not decide
    the rule. -/
theorem entry_chain_C88_stops_at_wire :
    decodeWire 88 cBytes84 = none ∧
    receiverAccept 88 cBytes84 = false := by
  exact ⟨wire_C88_padded_none, by decide⟩

/-- A's full chain: the 73-bit reading is the entry-admitted program
    running to 7; the 78-bit reading is a different program that
    traps. Same bytes, two programs, two executions. -/
theorem entry_chain_A73_vs_A78 :
    decodeWire 73 aBytes84 = some codeOnes7e ∧
    (sessionBootRawAt 20 rawOnes7e).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawOnes7e).map (fun p => p.1.finished))
      = some [(1, [.int 7])] ∧
    decodeWire 78 aBytes84 = some (codeOnes7e ++ [.pushNat 0]) ∧
    run 8 14 [] (codeOnes7e ++ [.pushNat 0])
      = .inl (.error .badFinalStack) := by
  exact ⟨wire_A73_is_compile_output, by decide, by decide,
    wire_A78_is_phantom_program, entry_A78_reading_traps⟩

/-- Summary: the wire → entry chain for A and C. -/
theorem receiverAcceptEntry84 :
    (decodeWire 84 cBytes84 = some codeOnes8e ∧
    (checkClosedWeighted 23 .int rawOnes8e).bind compile
      = some codeOnes8e ∧
    sessionBootRawAt 20 rawOnes8e = none ∧
    (sessionBootRawAt 23 rawOnes8e).isSome = true ∧
    (((sessionBootRawAt 23 rawOnes8e).map (runBootSession 2 16 16)).map
      (fun p => p.1.finished)) = some [(1, [.int 8])]) ∧
    (decodeWire 88 cBytes84 = none ∧
    receiverAccept 88 cBytes84 = false) ∧
    (decodeWire 73 aBytes84 = some codeOnes7e ∧
    (sessionBootRawAt 20 rawOnes7e).isSome = true ∧
    ((sessionRunRaw 2 16 16 rawOnes7e).map (fun p => p.1.finished))
      = some [(1, [.int 7])] ∧
    decodeWire 78 aBytes84 = some (codeOnes7e ++ [.pushNat 0]) ∧
    run 8 14 [] (codeOnes7e ++ [.pushNat 0])
      = .inl (.error .badFinalStack)) :=
  ⟨entry_chain_C84, entry_chain_C88_stops_at_wire,
    entry_chain_A73_vs_A78⟩

#print axioms receiverAcceptEntry84
