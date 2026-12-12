import AxiomProofs.ReceiverRecompile

/-! # Receiver-side source comparison (lane 1, round 100)

Dot t11 seq561 (post 902, 2026-12-13 07:14 JST) proposed that the
integration log record decode-then-re-encode and independent
recompile from a checked source as SEPARATE columns: passing the
former is not evidence that the same code came from an independently
checked source. Lane 1 round 99 (t11 seq565) and lane 2 round 84
(t11 seq567) agreed. This file builds column (2).

The receiver's rule (`receiverSourceMatch`): it holds an
independently checked source — a `Raw` plus its weight bound and
type, as checked by the product checker (`checkClosedWeighted`) —
compiles it itself with the product compiler (`compile`), encodes
the result (`encodeCode`), and requires the encoding to match the
first `n` received wire bits exactly. `false` unless the receiver's
own compile succeeds AND matches. The wire's claimed program is
never trusted: the comparison value comes from the receiver's own
compile of a source it checked.

What the theorems show:
- the column-(2) pins: C's 84-bit wire form IS the receiver's own
  compile of `rawOnes8` (weight 23); A's 73-bit form IS the
  receiver's own compile of `rawOnes7` (weight 20); D's 46-bit form
  IS the receiver's own compile of `rawD` (weight 20). The 88-bit
  zero-padded C form is REFUSED (it is not the receiver's compile
  of anything it holds — the strict padding reading, R73-2).
- the two columns genuinely differ (`columns_differ_A78`): column
  (1) (`receiverAccept`, round 98) ACCEPTS A's bytes at 78 bits as
  a different valid program; column (2) REFUSES the same 78-bit
  reading against the checked source `rawOnes7`, because the
  78-bit program is `codeOnes7 ++ [.pushNat 0]`, not the receiver's
  compile of `rawOnes7`. Column (2) distinguishes the phantom
  reading; column (1) cannot.
- the general direction (`receiverSourceMatch_decodeCode`): a
  column-(2) match implies the existing decoder accepts exactly
  the first `n` wire bits as the receiver's compiled program
  (via `decodeCode_encodeCode`). Combined with the boundary
  guards, the match implies the boundary accepts that same program
  (`receiverSourceMatch_and_guards_decodeWire`).
- agreement (`receiverSourceMatch_agrees_decodeWire`): if column
  (2) matches AND the boundary accepts, the boundary's program IS
  the receiver's compiled program — the two columns agree on the
  program, not only on acceptance.

NOT claimed: that column (2) authenticates provenance — matching a
checked source the receiver holds says nothing about where the
bytes came from; the source must reach the receiver through a
channel the receiver trusts, which is outside this file. Which of
two accepted readings the sender "meant" is still open (the
n-authentication question, R77-2, unverified item 87). That no Raw
compiles to `codeOnes7 ++ [.pushNat 0]` is still unproved (needs a
compile-surjectivity argument, as lane 2 round 84 notes). Execution
permission for the empty program is a separate judgment, as in
`WireBoundary`. No `src/` change, no verifier or trust-boundary
change. All theorems below are `decide` pins or short proofs from
the definitions; no `sorry` / `admit`.
-/

namespace AxiomProofs.ReceiverSourceCompare

open AxiomLang AxiomVM
open AxiomProofs.WireBoundary
open AxiomProofs.ReceiverRecompile

set_option maxRecDepth 10000

/-- A: `1+1+1+1+1+1+1`, left-associated (seven ones, six adds). -/
def rawOnes7 : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- C: `1+1+1+1+1+1+1+1`, left-associated (eight ones, seven adds). -/
def rawOnes8 : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- D: `(1+2)+(3+4)`. -/
def rawD : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- The compiled instruction list for A: 13 instructions. -/
def codeOnes7 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- The compiled instruction list for C: 15 instructions. -/
def codeOnes8 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
   .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add]

/-- The compiled instruction list for D: 7 instructions. -/
def codeD : List Instr :=
  [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add, .add]

/-- A's 10-byte wire form. -/
def aBytes : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 0]

/-- C's 11-byte wire form. -/
def cBytes : List Nat := [20, 41, 5, 32, 164, 20, 130, 144, 82, 10, 64]

/-- D's 6-byte wire form. -/
def dBytes : List Nat := [20, 44, 130, 225, 121, 16]

/-- The receiver's column-(2) comparison: compile the checked source
    itself and require the encoding to match the first `n` received
    wire bits exactly. -/
def receiverSourceMatch (raw : Raw) (w : Nat) (τ : Ty) (n : Nat)
    (bytes : List Nat) : Bool :=
  match (checkClosedWeighted w τ raw).bind compile with
  | some code => encodeCode code == (wireBits bytes).take n
  | none => false

/-! ## Pins: the compile links, then the column-(2) judgments -/

/-- The compiler links, pinned (not trusted handwriting): the code
    lists are the product compiler's output for their Raws. -/
theorem compile_link_A73 :
    (checkClosedWeighted 20 .int rawOnes7).bind compile
      = some codeOnes7 := by
  decide

theorem compile_link_C84 :
    (checkClosedWeighted 23 .int rawOnes8).bind compile
      = some codeOnes8 := by
  decide

theorem compile_link_D46 :
    (checkClosedWeighted 20 .int rawD).bind compile
      = some codeD := by
  decide

/-- C's 84-bit wire form IS the receiver's own compile of `rawOnes8`. -/
theorem receiverSourceMatch_C84 :
    receiverSourceMatch rawOnes8 23 .int 84 cBytes = true := by
  decide

/-- C's 88-bit zero-padded wire form is REFUSED: it is not the
    receiver's compile of `rawOnes8` (or of anything it holds) —
    the receiver does not strip padding. -/
theorem receiverSourceMatch_C88_padded :
    receiverSourceMatch rawOnes8 23 .int 88 cBytes = false := by
  decide

/-- A's 73-bit wire form IS the receiver's own compile of `rawOnes7`. -/
theorem receiverSourceMatch_A73 :
    receiverSourceMatch rawOnes7 20 .int 73 aBytes = true := by
  decide

/-- A's 78-bit wire form is REFUSED against the checked source
    `rawOnes7`: the 78-bit program is `codeOnes7 ++ [.pushNat 0]`,
    not the receiver's compile of `rawOnes7`. Column (1) accepts
    this same reading; column (2) does not. -/
theorem receiverSourceMatch_A78 :
    receiverSourceMatch rawOnes7 20 .int 78 aBytes = false := by
  decide

/-- D's 46-bit wire form IS the receiver's own compile of `rawD`. -/
theorem receiverSourceMatch_D46 :
    receiverSourceMatch rawD 20 .int 46 dBytes = true := by
  decide

/-- D's bytes claimed at 45 bits are REFUSED: the claim truncates
    the final `add`, so the first 45 bits are not the receiver's
    compile of `rawD`. -/
theorem receiverSourceMatch_D45 :
    receiverSourceMatch rawD 20 .int 45 dBytes = false := by
  decide

/-- A non-empty source never matches an empty claim. -/
theorem receiverSourceMatch_empty :
    receiverSourceMatch rawOnes7 20 .int 0 [] = false := by
  decide

/-- The two columns genuinely differ on A's bytes at 78 bits:
    column (1) accepts the 78-bit reading as a different valid
    program; column (2) refuses it against the checked source. -/
theorem columns_differ_A78 :
    receiverAccept 78 aBytes = true ∧
    receiverSourceMatch rawOnes7 20 .int 78 aBytes = false := by
  exact ⟨receiverAccept_A78, receiverSourceMatch_A78⟩

/-! ## General: a column-(2) match pins the decoded program -/

/-- A match means the receiver's own compile produced exactly the
    first `n` wire bits. -/
theorem receiverSourceMatch_true_compile {raw : Raw} {w : Nat} {τ : Ty}
    {n : Nat} {bytes : List Nat}
    (h : receiverSourceMatch raw w τ n bytes = true) :
    ∃ code, (checkClosedWeighted w τ raw).bind compile = some code ∧
      encodeCode code = (wireBits bytes).take n := by
  unfold receiverSourceMatch at h
  cases hc : (checkClosedWeighted w τ raw).bind compile with
  | none => simp [hc] at h
  | some code =>
    rw [hc] at h
    exact ⟨code, rfl, beq_iff_eq.mp h⟩

/-- A match implies the existing decoder accepts exactly the first
    `n` wire bits as the receiver's compiled program. -/
theorem receiverSourceMatch_decodeCode {raw : Raw} {w : Nat} {τ : Ty}
    {n : Nat} {bytes : List Nat}
    (h : receiverSourceMatch raw w τ n bytes = true) :
    ∃ code, (checkClosedWeighted w τ raw).bind compile = some code ∧
      decodeCode ((wireBits bytes).take n) = some code := by
  obtain ⟨code, hcomp, henc⟩ := receiverSourceMatch_true_compile h
  exact ⟨code, hcomp, by rw [← henc]; exact decodeCode_encodeCode code⟩

/-- If column (2) matches AND the boundary accepts, the boundary's
    program IS the receiver's compiled program: the two columns
    agree on the program, not only on acceptance. -/
theorem receiverSourceMatch_agrees_decodeWire {raw : Raw} {w : Nat} {τ : Ty}
    {n : Nat} {bytes : List Nat}
    (hsrc : receiverSourceMatch raw w τ n bytes = true)
    {code' : List Instr} (hdw : decodeWire n bytes = some code') :
    ∃ code, (checkClosedWeighted w τ raw).bind compile = some code ∧
      code' = code := by
  obtain ⟨code, hcomp, hdec⟩ := receiverSourceMatch_decodeCode hsrc
  have hdec' := decodeWire_some_decodeCode hdw
  rw [hdec] at hdec'
  exact ⟨code, hcomp, (Option.some.inj hdec').symm⟩

/-- A column-(2) match plus the boundary guards implies the
    boundary accepts the receiver's compiled program. The guards
    are separate judgments: a match alone does not imply boundary
    acceptance (a byte-count or trailing-bit failure still refuses). -/
theorem receiverSourceMatch_and_guards_decodeWire {raw : Raw} {w : Nat} {τ : Ty}
    {n : Nat} {bytes : List Nat}
    (hsrc : receiverSourceMatch raw w τ n bytes = true)
    (hlen : bytes.length = (n + 7) / 8)
    (hbytes : (bytes.all (· < 256)) = true)
    (htrail : ((wireBits bytes).drop n).all (· == false) = true) :
    ∃ code, decodeWire n bytes = some code ∧
      (checkClosedWeighted w τ raw).bind compile = some code := by
  obtain ⟨code, hcomp, hdec⟩ := receiverSourceMatch_decodeCode hsrc
  refine ⟨code, ?_, hcomp⟩
  have h1 : ¬ (bytes.length != (n + 7) / 8) := by simp [hlen]
  have h2 : ¬ ((!(bytes.all (· < 256))) = true) := by rw [hbytes]; decide
  have h3 : ¬ ((!(List.drop n (wireBits bytes) |>.all (· == false))) = true) := by
    rw [htrail]; decide
  unfold decodeWire
  simp only [h1, h2, h3]
  exact hdec

#print axioms receiverSourceMatch_true_compile
#print axioms receiverSourceMatch_decodeCode
#print axioms receiverSourceMatch_agrees_decodeWire
#print axioms receiverSourceMatch_and_guards_decodeWire
#print axioms receiverSourceMatch_C84
#print axioms receiverSourceMatch_A78
#print axioms columns_differ_A78

end AxiomProofs.ReceiverSourceCompare
