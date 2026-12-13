import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry

/-! Lane 2 round 74: admission does not predict executability (R72-1
    follow-up, lane-2 scope).

    Lane 3 round 72 (R72-1, `tests/adversarial/Round72WeightShapeAttack.lean`)
    showed the product receiver entry `sessionBootRawAt` admits a program
    whose `budget` stack slack exceeds the session `maxStack` 9, and the
    guest then traps with `stackOverflow` at runtime. This file pins the
    same gap from the lane-2 (session entry) side, so the entry's own
    test record states it: admission (weight) and executability (stack
    depth) are different judgments, and no admission path evaluates
    `budget`/`stackDepth`.

    The two trees are verbatim copies of lane 3's `zeros10L`/`zeros10R`
    (same names with an `L2` suffix); the pins below are the lane-2
    entry's own statements about them, not a re-assertion of lane 3's
    file. The false `artifactState` comment ("max live stack 2") that
    R72-1 reported is corrected in `src/AxiomVM/SessionEntry.lean` in
    the same commit; this file is the executable record of why.

    Scope: host-side Lean checks only (Lean 4.36.0). No admission rule
    is changed by this file: whether admission should evaluate `budget`
    (or bound `stackDepth` by the session maxStack) is a trust-boundary
    / permission-model change and stays a proposal for Ren's approval
    (R72-1 / unverified item 81). No new axiom: pins are `decide`,
    the summary theorem at most `[propext, Classical.choice,
    Quot.sound]` (checked below). QEMU side untouched (R68-3).
-/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- Ten `.litInt 0`, left-nested (verbatim copy of lane 3 R72-1 `zeros10L`). -/
def zeros10L2 : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add
    (.litInt 0) (.litInt 0)) (.litInt 0)) (.litInt 0)) (.litInt 0))
    (.litInt 0)) (.litInt 0)) (.litInt 0)) (.litInt 0)) (.litInt 0)

/-- Ten `.litInt 0`, right-nested (verbatim copy of lane 3 R72-1 `zeros10R`). -/
def zeros10R2 : Raw :=
  .add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0)
    (.add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0)
    (.add (.litInt 0) (.litInt 0)))))))))

/-- Weight cannot see shape: both trees weigh 19, so cap 20 admits both. -/
example : Raw.weight zeros10L2 = 19 := by decide
example : Raw.weight zeros10R2 = 19 := by decide
example : (sessionBootRawAt 20 zeros10L2).isSome = true := by decide
example : (sessionBootRawAt 20 zeros10R2).isSome = true := by decide

/-- `budget` can: same fuel 19, stack slack 2 vs 10 — the right tree's
    slack exceeds the session `maxStack` 9. -/
example : ((checkClosedWeighted 20 .int zeros10L2).bind fun e => budget e)
    = some (19, 2) := by decide
example : ((checkClosedWeighted 20 .int zeros10R2).bind fun e => budget e)
    = some (19, 10) := by decide

/-- Same admission, different runtime fate (quantum 2, 16 ticks,
    budget 32): left runs to 0, right traps `stackOverflow`. -/
example : ((sessionRunRaw 2 16 32 zeros10L2).map (fun p => p.1.finished))
    = some [(1, [.int 0])] := by decide
example : ((sessionRunRaw 2 16 32 zeros10R2).map (fun p => p.1.finished))
    = some [] := by decide
example : ((sessionRunRaw 2 16 32 zeros10R2).map (fun p => p.1.trapped))
    = some [(1, Trap.stackOverflow)] := by decide

/-- The contrast, as one theorem: admission (weight) does not predict
    executability (stack depth). -/
theorem admission_stack_gap :
    (sessionBootRawAt 20 zeros10L2).isSome = true ∧
    (sessionBootRawAt 20 zeros10R2).isSome = true ∧
    ((checkClosedWeighted 20 .int zeros10R2).bind fun e => budget e)
      = some (19, 10) ∧
    ((sessionRunRaw 2 16 32 zeros10L2).map (fun p => p.1.finished))
      = some [(1, [.int 0])] ∧
    ((sessionRunRaw 2 16 32 zeros10R2).map (fun p => p.1.trapped))
      = some [(1, Trap.stackOverflow)] := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

#print axioms admission_stack_gap

-- With quantum 4 and three ticks, the tenth push is the first that
-- exceeds maxStack. Count the faulting instruction in the fuel used.
private def rightPending (fuel : Nat) :=
  (sessionRunRaw 4 3 fuel zeros10R2).map fun (s, used) =>
    (used, s.finished.isEmpty, s.trapped.isEmpty,
      s.ready.map fun (p : Process) => (p.code.length, p.stack.length))

theorem right_stack_fuel_boundary :
    rightPending 8 = some (8, true, true, [(11, 8)]) ∧
    rightPending 9 = some (9, true, true, [(10, 9)]) ∧
    (sessionRunRaw 4 3 12 zeros10R2).map (fun (s, used) =>
      (used, s.ready.isEmpty, s.finished.isEmpty, s.trapped)) =
      some (10, true, true, [(1, Trap.stackOverflow)]) := by
  exact ⟨by decide, by decide, by decide⟩

#print axioms right_stack_fuel_boundary

-- Arithmetic specifications only. These do not model runtime ownership.
example (x : Int) : 0 - x = -x := Int.zero_sub x
example (x : Int) (h : 0 ≤ x) : x.toNat < 2^63 ↔ x < 2^63 := by omega

-- Magnitude must survive conversion before checking the receiver cap.
example : (sessionRunRaw 4 3 12 (.litInt (2^80))).isNone = true := by decide
example : (sessionRunRaw 4 3 12 (.litInt (-(2^80)))).isNone = true := by decide
example : (sessionRunRaw 4 3 12 (.litInt (-(2^31) - 1))).isNone = true := by decide
example : (sessionRunRaw 4 3 12 (.add (.litInt 2) (.litInt 3))).map
    (fun (s, used) => (used, s.finished)) = some (3, [(1, [.int 5])]) := by decide
