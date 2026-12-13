import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.CompileDepthTail
import AxiomProofs.PeakFormula
import AxiomProofs.AddTreeLength

open AxiomVM AxiomVM.Kernel
open AxiomLang
open AxiomProofs.CompileDepth
open AxiomProofs.CompileDepthTail
open AxiomProofs.PeakFormula
open AxiomProofs.AddTreeLength

/-! Lane 2 round 98: the "completes at the peak" assembly
    (unverified item 100, final piece).

    Round 97 closed the exactness direction in full generality:
    at any cap strictly below `peakDepth code`, a run from the
    empty stack can never complete (`execPartial_not_done_below_peak`
    in `tests/StackLengthTracking.lean`), and pinned D/C/A
    completing at their peaks by `rfl`. What was still open was
    the assembled general theorem — for every addition tree, the
    compiled code completes when run at its peak. This file
    assembles it from the three pieces that already existed:

    (1) `stackDepth_eq_treePeak`: the product stack budget
        `stackDepth e` equals dot's formula `treePeak r` on
        addition trees — the two recurrences are literally the
        same (`max da (db + 1)` vs `max (treePeak a) (1 +
        treePeak b)`), so this is an induction on `AddTreeExpr`.
    (2) `exec_done_execPartial`: the converse of the product
        `execPartial_done_exec` (Kernel.lean) — a completed `exec`
        run is a completed `execPartial` run with used fuel
        `fuel - fuel'`. Proved by the same induction, using
        `exec_fuel_exact` for the fuel arithmetic.
    (3) `addTree_completes_at_peak`: `compile_budget_correct`
        (VM.lean) runs an addition tree to `.cont [val] 0` at cap
        `stackDepth e`; by (1) that cap is `treePeak r`, and by
        lane 1 round 104 (`addTreeExpr_peakDepth`) that is the
        peak of the compiled code; by (2) the same run completes
        under `execPartial` with used fuel `code.length`.

    The assembled statement is therefore: for every addition
    tree, `peakDepth code = treePeak r` AND `execPartial
    (treePeak r) [] code.length code [] = .done [val]
    code.length`. Together with round 97's exactness direction,
    the peak is now exact in both directions for addition trees:
    below the peak no completion is possible, at the peak the
    run completes. The D instance is pinned through the general
    theorem (not by `rfl`), and a left-associated 3-leaf
    instance is pinned the same way.

    Scope: addition trees only (`AddTreeExpr`), closed
    environments, `.int`/`.nat` leaves. No `src/` change, no
    verifier or trust-boundary change. No `sorry` / `admit`.
    Item 100 is CLOSED by this file together with
    `tests/PeakTrapBelow.lean` (lane 2 round 99): this file proves
    the completes-at-peak half; `PeakTrapBelow` proves the
    `.stackOverflow`-at-peak-minus-one half
    (`addTree_traps_at_peak_minus_one`). (Lane 4 (149) §2 correction
    received: at round 98 the CLOSED wording was premature — the
    `.stackOverflow` half was still open; round 99 closes it.)
-/

/-- The product stack budget equals dot's peak formula on
    addition trees: the recurrences coincide. -/
theorem stackDepth_eq_treePeak {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) : stackDepth e = some (treePeak r) := by
  induction h with
  | litNat n => rfl
  | litInt n => rfl
  | add _ _ iha ihb =>
      simp only [stackDepth, treePeak, iha, ihb]
      congr 1
      omega

/-- Converse of the product `execPartial_done_exec`: a completed
    `exec` run is a completed `execPartial` run with used fuel
    `fuel - fuel'`. -/
theorem exec_done_execPartial {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (fuel' : Nat),
    exec maxStack env fuel code s = .cont s' fuel' →
    execPartial maxStack env fuel code s = .done s' (fuel - fuel') := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          rw [exec_nil] at h
          obtain ⟨rfl, rfl⟩ := h
          rfl
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          rw [exec_nil] at h
          obtain ⟨rfl, rfl⟩ := h
          have hsub : fuel + 1 - (fuel + 1) = 0 := by omega
          rw [hsub]
          rfl
      | cons i code =>
          simp only [exec] at h
          cases hstep : step maxStack env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              have hrec := ih code s'' s' fuel' h
              have hle : fuel' ≤ fuel := by
                have hex := exec_fuel_exact maxStack env fuel code s'' s' fuel' h
                omega
              simp only [execPartial, hstep, hrec]
              congr 1
              omega

/-- The assembled general peak theorem for addition trees: the
    compiled code peaks exactly at `treePeak r`, and running it
    at that peak (with exactly `code.length` fuel, from the empty
    stack) completes with the tree's value, using all the fuel. -/
theorem addTree_completes_at_peak {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) {code : List Instr} (hc : compile e = some code)
    {val : Value} (hval : valueOf τ (e.eval .nil) = some val) :
    peakDepth code = (treePeak r : Int) ∧
    execPartial (treePeak r) [] code.length code [] =
      .done [val] code.length := by
  refine ⟨addTreeExpr_peakDepth h hc, ?_⟩
  have hd : stackDepth e = some (treePeak r) := stackDepth_eq_treePeak h
  have hexec := compile_budget_correct e .nil (by rfl) hc hd hval []
  simp only [List.length_nil, Nat.add_zero] at hexec
  have hpart := exec_done_execPartial code.length code [] [val] 0 hexec
  simpa using hpart

/-- D through the general theorem: `(1+2)+(3+4)` peaks at 3 and
    completes at cap 3 in 7 instructions with value 10. -/
theorem peak_completes_D :
    execPartial 3 [] 7
      [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add, .add] [] =
      .done [.int 10] 7 := by
  have h := addTree_completes_at_peak
    (AddTreeExpr.add
      (AddTreeExpr.add (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 2))
      (AddTreeExpr.add (AddTreeExpr.litInt 3) (AddTreeExpr.litInt 4)))
    (hc := rfl) (hval := rfl)
  exact h.2

/-- Left-associated 3-leaf tree through the general theorem:
    `(1+1)+1` peaks at 2 and completes at cap 2 in 5 instructions
    with value 3. -/
theorem peak_completes_left3 :
    execPartial 2 [] 5
      [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add] [] =
      .done [.int 3] 5 := by
  have h := addTree_completes_at_peak
    (AddTreeExpr.add
      (AddTreeExpr.add (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 1))
      (AddTreeExpr.litInt 1))
    (hc := rfl) (hval := rfl)
  exact h.2

/-- Summary: budget/formula agreement, the exec/execPartial
    correspondence, the assembled general theorem, and the D /
    left-3 instances through it. -/
theorem peak_completes_at_peak98 :
    (∀ {r : Raw} {τ : Ty} {e : Expr [] τ},
      AddTreeExpr r e → stackDepth e = some (treePeak r)) ∧
    (∀ {maxStack : Nat} {env : List Value} (fuel : Nat)
      (code : List Instr) (s s' : List Value) (fuel' : Nat),
      exec maxStack env fuel code s = .cont s' fuel' →
      execPartial maxStack env fuel code s = .done s' (fuel - fuel')) ∧
    (∀ {r : Raw} {τ : Ty} {e : Expr [] τ},
      AddTreeExpr r e → ∀ {code : List Instr},
      compile e = some code → ∀ {val : Value},
      valueOf τ (e.eval .nil) = some val →
      peakDepth code = (treePeak r : Int) ∧
      execPartial (treePeak r) [] code.length code [] =
        .done [val] code.length) :=
  ⟨@stackDepth_eq_treePeak, @exec_done_execPartial,
   @addTree_completes_at_peak⟩

#print axioms stackDepth_eq_treePeak
#print axioms exec_done_execPartial
#print axioms addTree_completes_at_peak
#print axioms peak_completes_D
#print axioms peak_completes_left3
#print axioms peak_completes_at_peak98
