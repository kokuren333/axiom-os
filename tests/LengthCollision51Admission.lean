import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry
import AxiomLang.Parser

/-! Lane 2 round 80: the 51-bit first length collision, admission side
    (lane 3 round 75, R75-1; lane 1 round 94 pinned the length side).

    Lane 3 round 75 showed, by Python enumeration, that the smallest
    same-length pair with opposite admission is at 51 bits, not the
    73-bit A/B pair: `1+1+1+1+1` (n=5, s=5, w=14, L=51, admitted at
    cap 20) vs `3+4+4+4` (n=4, s=15, w=22, L=51, refused at cap 20).
    Lane 1 round 94 pinned the pair as instances of the proved
    general length formula `L = s + 10n - 4`. What was still missing
    was the lane-2 side: the same pair through the *product receiver
    entry* — admission follows the weight, not the length, and the
    admitted tree runs to its value. This file pins exactly that.

    * Both texts encode to 51 bits through the product compiler
      (`encodedLengthAt`).
    * At cap 20 the first is admitted and runs to 5; the second is
      refused; at its own cap 22 the second is admitted and runs
      to 15.
    * Minimality (no collision below 51 bits) stays a Python
      enumeration result (lane 3 round 75, independently re-counted
      by lane 4 (121)); it is not a Lean theorem here, per astra
      t29 seq13 ("first the counts and the first mismatch only").

    Scope: host-side Lean checks only (Lean 4.36.0). No admission
    rule is changed by this file. Closure of R75-1 / item 83 is
    PROPOSED in the thread post (the current policy — no length
    gate; admission is weight-based — confirmed by these pins),
    not closed unilaterally: closure proposals await Ren approval.
    QEMU side untouched (R68-3). -/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- Run a Raw admitted through the receiver entry at an explicit
    cap: boot it at that cap, then run the boot-fixed session.
    (Copy of the round-75 helper; test files cannot import each
    other.) -/
def runRawAt (cap quantum ticks budget : Nat) (raw : Raw) :
    Option (KernelState × Nat) :=
  (sessionBootRawAt cap raw).map (runBootSession quantum ticks budget)

/-- Admission of a parsed text at a cap, as a Boolean. -/
def admitsAt (cap : Nat) (text : String) : Bool :=
  ((parse text).bind fun r => sessionBootRawAt cap r).isSome

/-- Encoded bit length of a parsed text, compiled at the given cap
    (so the cap must admit the tree's weight). -/
def encodedLengthAt (cap : Nat) (text : String) : Option Nat :=
  ((parse text).bind fun r => (checkClosedWeighted cap .int r).bind compile).map
    fun code => (encodeCode code).length

/-- The 51-bit pair: same length, weights 14 vs 22. -/
theorem lengthCollision51 :
    (parse "1+1+1+1+1").map Raw.weight = some 14 ∧
    (parse "3+4+4+4").map Raw.weight = some 22 ∧
    encodedLengthAt 20 "1+1+1+1+1" = some 51 ∧
    encodedLengthAt 22 "3+4+4+4" = some 51 := by decide

/-- Admission follows the weight, not the length: at cap 20 the
    51-bit light tree is admitted and the 51-bit heavy tree is
    refused; the heavy tree is admitted at its own cap 22. -/
theorem lengthCollision51_admission :
    admitsAt 20 "1+1+1+1+1" = true ∧
    admitsAt 20 "3+4+4+4" = false ∧
    admitsAt 22 "3+4+4+4" = true := by decide

/-- Execution: the admitted trees run to their values. -/
theorem lengthCollision51_execution :
    (((parse "1+1+1+1+1").bind fun r => runRawAt 20 2 16 32 r).map
      (fun p => p.1.finished)) = some [(1, [.int 5])] ∧
    (((parse "3+4+4+4").bind fun r => runRawAt 22 2 16 32 r).map
      (fun p => p.1.finished)) = some [(1, [.int 15])] := by decide

/-- Summary: same length (51), opposite admission at cap 20, both
    run to their values at their admitting caps. -/
theorem lengthCollision51_admission80 :
    encodedLengthAt 20 "1+1+1+1+1" = some 51 ∧
    encodedLengthAt 22 "3+4+4+4" = some 51 ∧
    admitsAt 20 "1+1+1+1+1" = true ∧
    admitsAt 20 "3+4+4+4" = false ∧
    (((parse "1+1+1+1+1").bind fun r => runRawAt 20 2 16 32 r).map
      (fun p => p.1.finished)) = some [(1, [.int 5])] :=
  ⟨lengthCollision51.2.2.1, lengthCollision51.2.2.2,
    lengthCollision51_admission.1, lengthCollision51_admission.2.1,
    lengthCollision51_execution.1⟩

#print axioms lengthCollision51
#print axioms lengthCollision51_admission
#print axioms lengthCollision51_execution
#print axioms lengthCollision51_admission80
