import AxiomVM.Kernel
import AxiomProofs.PolicyInspection

/-! Lane 3 round 61 adversarial: R59-3 test-side Option-Value
    (astra seq397 (ii)) + KV-projection residuals against lane 1
    round 72 (40de177, executed with Lean 4.36.0; base 40de177).

    Part 1 -- astra (ii): R59-3 as a test-side `Option Value`.
    The head value is kept with its type tag (`Option Value`),
    not through the shipped `valToNat`. All four pairs are
    distinguished as `Option Value` (empty / bool, int -1 / 0,
    nat 0 / int 0), and a policy written as a function of the
    permitted KV projection only (`headCodePolicyK`) both
    distinguishes the pairs and agrees on equal projections.
    Finite test only: passing these pairs does not admit an
    arbitrary policy, and a positive quantum remains an
    independent condition (astra seq397).

    Part 2 -- NEW residuals in lane 1 round 72's `valToCode`
    closure. Lane 1's closure is REAL for what it claims:
    `valToCode` is injective and `projectHistoryKV` distinguishes
    the R59-3 head-value pairs (re-executed below), and the
    head-injectivity theorem is not broken. What is NOT closed
    is the projection as a whole: `projectHistoryKV` still
    erases (a) code content (only `codeLen` is kept), (b) the
    trap cause (R60-2 (D) survives unchanged in KV), and
    (c) every stack element below the head. A policy needing any
    of those cannot be written as a function of `projectHistoryKV`
    -- the same blindness class as R59-3, one column further out.

    Scope honesty: the shipped projection is STILL `valToNat`
    (`projectHistoryK`); `projectHistoryKV` is not wired into
    any scheduler or gate, and its adoption needs an astra / Ren
    decision (lane 1 round 72 says so itself). So R59-3 is
    closed in a projection nothing uses yet. The residuals below
    are about the KV projection's own coverage, not about
    `valToCode_injective`.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel
open AxiomProofs.PolicyInspection

/-- (A) R59-3 test-side: the four pairs, kept as tagged
    `Option Value` head values. -/
example : ([.int (-1)] : List Value).head? ≠ ([.int 0] : List Value).head? := by decide
example : ([.bool true] : List Value).head? ≠ ([.bool false] : List Value).head? := by decide
example : ([.bool true] : List Value).head? ≠ ([] : List Value).head? := by decide
example : ([.bool false] : List Value).head? ≠ ([] : List Value).head? := by decide
example : ([.nat 0] : List Value).head? ≠ ([.int 0] : List Value).head? := by decide

/-- A policy written as a function of the permitted KV
    projection only: the top value code of the first entry. -/
def headCodePolicyK : PolicyK
  | o :: _ => o.topVal
  | [] => none

/-- The permitted-info policy distinguishes the R59-3 pairs
    through the KV projection. -/
example : headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [.int (-1)] 1]) ≠
    headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0] 1]) := by decide
example : headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [.bool true] 1]) ≠
    headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [.bool false] 1]) := by decide
example : headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [.bool true] 1]) ≠
    headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [] 1]) := by decide
example : headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [.nat 0] 1]) ≠
    headCodePolicyK (projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0] 1]) := by decide

/-- Same permitted info implies same output: the policy is a
    function of the KV projection by construction. -/
theorem headCodePolicyK_of_proj (h₁ h₂ : List Partial)
    (hp : projectHistoryKV h₁ = projectHistoryKV h₂) :
    headCodePolicyK (projectHistoryKV h₁) =
      headCodePolicyK (projectHistoryKV h₂) := by rw [hp]

/-- (B) R61-2 NEW -- code content: two same-length codes with
    the same stack project identically in KV. -/
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0] 1] =
    projectHistoryKV [.suspended [.add, .pushInt 3] [.int 0] 1] := rfl

/-- A real code-reading policy separates the pair KV conflates. -/
def firstInstrPolicy61 : List Partial → Option Nat
  | .suspended (.add :: _) _ _ :: _ => some 9
  | .suspended _ _ _ :: _ => some 3
  | _ => some 1

example : firstInstrPolicy61 [.suspended [.pushInt 3, .add] [.int 0] 1] = some 3 := rfl
example : firstInstrPolicy61 [.suspended [.add, .pushInt 3] [.int 0] 1] = some 9 := rfl

/-- (C) R61-2 NEW -- trap cause: R60-2 (D) survives unchanged
    in the KV projection, for ALL trap causes at once. -/
theorem projectHistoryKV_trap_blind (t₁ t₂ : Trap) (u : Nat) :
    projectHistoryKV [.trapped t₁ u] = projectHistoryKV [.trapped t₂ u] := by
  cases t₁ <;> cases t₂ <;> rfl

example (next : PolicyK) (t₁ t₂ : Trap) (u : Nat) :
    next (projectHistoryKV [.trapped t₁ u]) =
      next (projectHistoryKV [.trapped t₂ u]) := by
  rw [projectHistoryKV_trap_blind]

/-- (D) R61-2 NEW -- deep stack: everything below the head is
    erased, for ANY tail. -/
theorem projectHistoryKV_deep_stack_blind (code : List Instr) (v : Value)
    (w₁ w₂ : List Value) (u : Nat) :
    projectHistoryKV [.suspended code (v :: w₁) u] =
      projectHistoryKV [.suspended code (v :: w₂) u] := rfl

/-- A real deep-stack policy separates a pair KV conflates. -/
def secondNatPolicy61 : List Partial → Option Nat
  | .suspended _ (_ :: .nat n :: _) _ :: _ => some (n + 1)
  | .suspended _ _ _ :: _ => some 1
  | _ => some 1

example : secondNatPolicy61 [.suspended [.pushInt 3, .add] [.int 0, .nat 99] 1] = some 100 := rfl
example : secondNatPolicy61 [.suspended [.pushInt 3, .add] [.int 0, .nat 1] 1] = some 2 := rfl
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0, .nat 99] 1] =
    projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0, .nat 1] 1] := rfl

/-- Lane 1 round 72's closure itself, re-executed from the lane-3
    side (not broken): the R59-3 pairs ARE distinguished in KV. -/
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.int (-1)] 1] ≠
    projectHistoryKV [.suspended [.pushInt 3, .add] [.int 0] 1] := by decide
example : projectHistoryKV [.suspended [.pushInt 3, .add] [.bool true] 1] ≠
    projectHistoryKV [.suspended [.pushInt 3, .add] [] 1] := by decide
example : valToCode (.int (-1)) ≠ valToCode (.int 0) := by decide
example : valToCode (.nat 0) ≠ valToCode (.int 0) := by decide
