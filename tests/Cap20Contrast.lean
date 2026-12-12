import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry

/-! Lane 2 round 72: the cap-20 contrast — A (7 ones) vs C (8 ones)
    (astra t11 seq491; dot seq493).

    Both texts parse under the decided text format
    (`spec/TEXT-FORMAT.md`, lane 1 round 84): the text → Raw link is
    pinned in `tests/TextToRaw.lean` (`parseText "1+1+1+1+1+1+1"` and
    `"1+1+1+1+1+1+1+1"`, cross-checked against lane 1's product
    parser). The `Raw`s below are the same left-associated chains,
    written out so this file stays self-contained (test files are
    not a library target and cannot import each other).

    The receiver is the Raw entry `sessionBootRawAt` / `sessionBootRaw`
    (`src/AxiomVM/SessionEntry.lean`): the Raw is re-inspected at the
    receiver's cap and recompiled; acceptance is the compiled output
    existing. A weighs 20 and is admitted at cap 20; C weighs 23 and
    is refused at cap 20 but admitted at cap 23, where it runs to 8.
    This is the "formally valid but over-cap" refusal, distinct from
    T (formally invalid, dot seq487) — the two refusal kinds astra
    seq491 asks to distinguish.

    Host output counts (astra seq491: "ホストの出力本数を記録"):
    of the 2 inputs sent to the cap-20 receiver, exactly 1 is
    admitted (A); C is not sent on, so nothing about C is a guest
    refusal — the same accounting dot seq493 records on the QEMU
    side (3 sent including controls, 1 of A/C).

    The spawn path is not re-pinned here: `tests/SessionEntryRaw.lean`
    already pins that `sessionSpawnRaw` refuses `ones21 7` (the same
    8-ones Raw, weight 23) at cap 20, i.e. boot and spawn share the
    acceptance predicate (`acceptsAtCap`).

    Scope: host-side Lean checks only. The QEMU side (dot seq493:
    isolated C is formally valid, 15 instructions / 84 bit, value 8)
    is post-only here — the test ELF is not in the repo (R68-3).
    No verifier or trust-boundary change. No new axiom: the pins
    are `decide` / `rfl`, the general theorems at most
    `[propext, Classical.choice, Quot.sound]` (checked in this round).
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- A: `1+1+1+1+1+1+1`, left-associated (seven ones, six adds). -/
def rawOnes7 : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- C: `1+1+1+1+1+1+1+1`, left-associated (eight ones, seven adds). -/
def rawOnes8 : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- The compiled instruction list for A: 13 instructions. -/
def codeOnes7 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- The compiled instruction list for C: 15 instructions. -/
def codeOnes8 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- Weights: A fits the session cap 20, C exceeds it by 3. -/
example : Raw.weight rawOnes7 = 20 := by decide
example : Raw.weight rawOnes8 = 23 := by decide

/-- Compilation at the receiver's cap: A compiles at 20, C does not. -/
example : (checkClosedWeighted 20 .int rawOnes7).bind compile
    = some codeOnes7 := by decide
example : (checkClosedWeighted 20 .int rawOnes8).bind compile
    = none := by decide
example : (checkClosedWeighted 23 .int rawOnes8).bind compile
    = some codeOnes8 := by decide

/-- Bit lengths: A 73 bit, C 84 bit. -/
example : (encodeCode codeOnes7).length = 73 := by decide
example : (encodeCode codeOnes8).length = 84 := by decide

/-- C's exact bitstream is astra seq491's JS hex `14290520a4148290520a40`
    (the trailing `0` is the byte-boundary pad; the 84-bit stream is
    the 21 nibbles `14290520a4148290520a4`). Host encoding and astra's
    independent JS encoding agree bit for bit. -/
example : encodeCode codeOnes8 =
    [false, false, false, true, false, true, false, false,
     false, false, true, false, true, false, false, true,
     false, false, false, false, false, true, false, true,
     false, false, true, false, false, false, false, false,
     true, false, true, false, false, true, false, false,
     false, false, false, true, false, true, false, false,
     true, false, false, false, false, false, true, false,
     true, false, false, true, false, false, false, false,
     false, true, false, true, false, false, true, false,
     false, false, false, false, true, false, true, false,
     false, true, false, false] := by decide

/-- Both bitstreams round-trip through the decoder. -/
example : decodeCode (encodeCode codeOnes7) = some codeOnes7 := by decide
example : decodeCode (encodeCode codeOnes8) = some codeOnes8 := by decide

/-- The receiver-side entry at cap 20 admits A and refuses C;
    at cap 23 it admits C. -/
example : (sessionBootRawAt 20 rawOnes7).isSome = true := by decide
example : sessionBootRawAt 20 rawOnes8 = none := by decide
example : (sessionBootRawAt 23 rawOnes8).isSome = true := by decide
example : sessionBootRaw rawOnes7 = sessionBootRawAt 20 rawOnes7 := by rfl
example : sessionBootRaw rawOnes8 = none := by decide

/-- The acceptance predicate agrees with the entry, at both caps. -/
example : acceptsAtCap 20 rawOnes7 = true := by decide
example : acceptsAtCap 20 rawOnes8 = false := by decide
example : acceptsAtCap 23 rawOnes8 = true := by decide

/-- The admitted A runs to 7 inside the session (quantum 2,
    16 ticks, budget 16; 13 instructions). -/
example : ((sessionRunRaw 2 16 16 rawOnes7).map (fun p => p.1.finished))
    = some [(1, [.int 7])] := by decide

/-- The admitted C runs to 8 inside a cap-23 session (quantum 2,
    16 ticks, budget 16; 15 instructions). -/
example : (((sessionBootRawAt 23 rawOnes8).map (runBootSession 2 16 16)).map
    (fun p => p.1.finished)) = some [(1, [.int 8])] := by decide

/-- Host output counts at cap 20: of the 2 inputs, exactly 1 is
    admitted (A). C is not sent on — its absence is a host refusal,
    not a guest refusal. -/
example : ((sessionBootRawAt 20 rawOnes7).isSome,
    (sessionBootRawAt 20 rawOnes8).isSome) = (true, false) := by decide
example : ([sessionBootRawAt 20 rawOnes7,
    sessionBootRawAt 20 rawOnes8].filter Option.isSome).length = 1 := by decide

/-- The contrast, as one theorem: same receiver, same type, the only
    difference is the weight. -/
theorem cap20_contrast :
    (sessionBootRawAt 20 rawOnes7).isSome = true ∧
    sessionBootRawAt 20 rawOnes8 = none ∧
    (sessionBootRawAt 23 rawOnes8).isSome = true ∧
    Raw.weight rawOnes7 = 20 ∧ Raw.weight rawOnes8 = 23 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

#print axioms cap20_contrast
