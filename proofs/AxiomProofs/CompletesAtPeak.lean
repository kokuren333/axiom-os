import AxiomProofs.PeakFormula
import AxiomProofs.ReceiverSourceCompare
import AxiomVM.Kernel
import AxiomVM.VM

/-! # Completes at the peak: the assembled item-100 theorem (lane 1, round 110)

Closes the last open part of unverified item 100 (R84-1): the
"completes at the peak" direction for compiled addition trees as
one assembled theorem. The pieces existed separately —

* `compile_budget_correct` in `src/AxiomVM/VM.lean` gives
  completion at stack depth `stackDepth e` (under `exec`,
  with exactly `code.length` fuel);
* lane 1 round 104 gives `peakDepth (compile e) = treePeak r`
  (`addTreeExpr_peakDepth`);
* lane 2 round 97 gives the exactness direction
  (`execPartial_not_done_below_peak` in
  `tests/StackLengthTracking.lean`: below the peak, `.done` is
  impossible for any code);

— but assembling them into `execPartial (peak t) completes` for
every addition tree was not done (lane 2 round 97 doc). This
file does the assembly, with two new lemmas of its own:

* `exec_cont_execPartial_done`: the converse of
  `execPartial_done_exec` — a run that completes under `exec`
  also completes under `execPartial` with the same final stack
  (the used fuel is `fuel - fuel'`, stated existentially to keep
  the arithmetic clean);
* `stackDepth_eq_treePeak`: the product compiler's closed-form
  stack budget `stackDepth` equals dot's peak formula `treePeak`
  on every addition tree, so the budget `compile_budget_correct`
  runs at IS the peak.

Scope: pure addition trees (`AddTreeExpr`, closed `.int`
expressions) only; empty environment. No `src/` change, no
verifier or trust-boundary change. All theorems below are
inductions on the compiler / checker definitions plus `decide`
pins on concrete terms; no `sorry` / `admit`.
-/

namespace AxiomProofs.CompletesAtPeak

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.CompileDepth
open AxiomProofs.CompileDepthTail
open AxiomProofs.PeakFormula
open AxiomProofs.AddTreeLength
open AxiomProofs.ReceiverSourceCompare

/-- Converse of `execPartial_done_exec`: completing under `exec`
    also completes under `execPartial`, with the same final stack
    and `fuel' + used = fuel`. -/
theorem exec_cont_execPartial_done {m : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (fuel' : Nat),
    exec m env fuel code s = .cont s' fuel' →
    ∃ u, execPartial m env fuel code s = .done s' u ∧ fuel' + u = fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          simp only [exec_nil] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨0, rfl, rfl⟩
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          simp only [exec_nil] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨0, rfl, rfl⟩
      | cons i code =>
          simp only [exec] at h
          cases hstep : step m env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              obtain ⟨u', hrec, hsum⟩ := ih code s'' s' fuel' h
              exact ⟨u' + 1, by simp [execPartial, hstep, hrec], by omega⟩

/-- The product compiler's stack budget equals dot's peak formula
    on every addition tree. -/
theorem stackDepth_eq_treePeak {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) : stackDepth e = some (treePeak r) := by
  induction h with
  | litNat n => rfl
  | litInt n => rfl
  | add _ _ iha ihb =>
      simp only [stackDepth, treePeak, iha, ihb, Option.some.injEq]
      omega
/-- The assembled theorem: a compiled addition tree, run under
    `execPartial` at exactly its peak stack depth with exactly
    `code.length` fuel, completes with the single evaluated value
    on the stack. -/
theorem addTree_completes_at_peak {r : Raw} {e : Expr [] .int}
    (h : AddTreeExpr r e) :
    ∀ {code : List Instr}, compile e = some code →
      execPartial (treePeak r) [] code.length code [] =
        .done [.int (e.eval Env.nil)] code.length := by
  intro code hcomp
  have hdepth := stackDepth_eq_treePeak h
  have hval : valueOf .int (e.eval Env.nil)
      = some (.int (e.eval Env.nil)) := rfl
  have henv : envValues Env.nil = some ([] : List Value) := rfl
  have hexec := compile_budget_correct e Env.nil henv hcomp hdepth hval []
  obtain ⟨u, hdone, hsum⟩ :=
    exec_cont_execPartial_done code.length code [] _ 0 hexec
  have hu : u = code.length := by omega
  subst hu
  exact hdone

/-- D pin: peak 3, completes with value 10. -/
theorem completes_at_peak_D :
    execPartial 3 [] codeD.length codeD [] = .done [.int 10] codeD.length := by
  have h := addTree_completes_at_peak
    (AddTreeExpr.add (AddTreeExpr.add (AddTreeExpr.litInt 1)
      (AddTreeExpr.litInt 2))
      (AddTreeExpr.add (AddTreeExpr.litInt 3) (AddTreeExpr.litInt 4)))
    (code := codeD) (by decide)
  simpa [treePeak, Expr.eval] using h

/-- C pin: peak 2, completes with value 8. -/
theorem completes_at_peak_C :
    execPartial 2 [] codeOnes8.length codeOnes8 [] =
      .done [.int 8] codeOnes8.length := by
  have h := addTree_completes_at_peak
    (AddTreeExpr.add (AddTreeExpr.add (AddTreeExpr.add (AddTreeExpr.add
      (AddTreeExpr.add (AddTreeExpr.add (AddTreeExpr.add
        (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1)) (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1)) (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1)) (AddTreeExpr.litInt 1))
    (code := codeOnes8) (by decide)
  simpa [treePeak, Expr.eval] using h

/-- A pin: peak 2, completes with value 7. -/
theorem completes_at_peak_A :
    execPartial 2 [] codeOnes7.length codeOnes7 [] =
      .done [.int 7] codeOnes7.length := by
  have h := addTree_completes_at_peak
    (AddTreeExpr.add (AddTreeExpr.add (AddTreeExpr.add (AddTreeExpr.add
      (AddTreeExpr.add (AddTreeExpr.add
        (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1)) (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1)) (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1))
    (code := codeOnes7) (by decide)
  simpa [treePeak, Expr.eval] using h

/-- Summary: the general assembled theorem and the D/C/A pins. -/
theorem completes_at_peak110 :
    (∀ {r : Raw} {e : Expr [] .int}, AddTreeExpr r e →
      ∀ {code : List Instr}, compile e = some code →
      execPartial (treePeak r) [] code.length code [] =
        .done [.int (e.eval Env.nil)] code.length) ∧
    execPartial 3 [] codeD.length codeD [] = .done [.int 10] codeD.length ∧
    execPartial 2 [] codeOnes8.length codeOnes8 [] =
      .done [.int 8] codeOnes8.length ∧
    execPartial 2 [] codeOnes7.length codeOnes7 [] =
      .done [.int 7] codeOnes7.length :=
  ⟨@addTree_completes_at_peak, completes_at_peak_D,
   completes_at_peak_C, completes_at_peak_A⟩

#print axioms exec_cont_execPartial_done
#print axioms stackDepth_eq_treePeak
#print axioms addTree_completes_at_peak
#print axioms completes_at_peak_D
#print axioms completes_at_peak_C
#print axioms completes_at_peak_A
#print axioms completes_at_peak110

end AxiomProofs.CompletesAtPeak
