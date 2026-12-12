import AxiomVM.VM
import AxiomProofs.Checker

/-! # End-to-end chain, one example (lane 1, round 77; astra seq434)

    Astra seq434 (thread 11) sets the next integration goal as
    reproducing, on ONE build, "run / refuse / keep running", and
    assigns lane 1: "入力、型付き式、コンパイル出力、実行結果の
    どこまで定理でつながるかを一例で示す" -- show, on one example,
    how far input, typed expression, compile output and execution
    result are connected by theorems.

    This file is that one example: the submission `(1 + 2) + (3 + 4)`
    as untyped `Raw`, carried all the way to a VM run returning 10.
    The chain is:

    (1) `infer` accepts the submission at type `.int`
        (`infer [] rawAdd = some ⟨.int, exprAdd⟩`, by `rfl`).
    (2) What was accepted IS what was submitted: erasing the typed
        expression reproduces the submission, by the machine-checked
        `infer_erase` (not just this instance -- the `example`
        below applies the theorem).
    (3) The accepted program evaluates to 10 (`exprAdd.eval .nil = 10`).
    (4) It compiles to 7 instructions (`compile exprAdd = some codeAdd`).
    (5) The VM runs those instructions to `.int 10`
        (`run 8 7 [] codeAdd = .inl (.ok (.int 10))`).
    (6) The general link: `compile_correct` (lane 2) turns the
        compile step into an execution guarantee for ANY initial
        stack, with existential budgets -- `endToEnd_add` bundles
        (1)-(6) into one statement.

    Scope, stated plainly (what this does NOT show):
    - The submission is hand-built `Raw`, not text: there is no
      parser yet, so text-to-`Raw` fidelity is not covered.
    - The example is in the first-order fragment: `lam` / `app` /
      `repeat` do not compile (`compile` returns `none` for them),
      so the chain stops at (1)-(3) for those.
    - Fuel (7) and stack bound (8) are fixed for this example;
      `compile_correct` gives existential budgets, not a closed-form
      bound (see `AxiomVM.budget` / `weighted_gate_to_select_vm`
      for the gate-weight connection).
    - No refusal is shown here: the acceptance test (A-D, fixed
      quantum 2, cap 20) is the host-side work of lane 2 / dot,
      and the same-process-refuse-then-run test is lane 3's
      independent check. This file is the positive leg only.
    - No fairness or time bound is claimed from any of this.

    Round 78 adds the contrast pair (astra seq438): `D` above and
    `D' = (1 + (2 + 3)) + 4`. Both evaluate to 10, both compile to
    7 instructions, and (per astra seq438's postfix simulation,
    NOT Lean-verified here) both have max stack depth 3 and the
    same depth-sum 4. What the machine DOES check: the two
    compiled lists differ, and cross-wiring them fails -- binding
    `D'`'s code to `D`'s submission (or vice versa) is rejected
    by the compile step itself. So a matcher that compares
    compiled code against the submission distinguishes the two
    programs even though result, length and depth agree.

    All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.EndToEnd

open AxiomLang AxiomVM

/-- The submitted source: `(1 + 2) + (3 + 4)` as untyped `Raw`. -/
def rawAdd : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- The same program as a typed expression. -/
def exprAdd : Expr [] .int :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- The compiled instruction list: 7 instructions. -/
def codeAdd : List Instr :=
  [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add, .add]

/-- (1) The checker accepts the submission, at type `.int`. -/
example : infer [] rawAdd = some ⟨.int, exprAdd⟩ := rfl

/-- (2) What was accepted IS what was submitted (this instance). -/
example : Expr.erase exprAdd = rawAdd := rfl

/-- (2') The same fidelity, via the machine-checked theorem
    `infer_erase` -- not just the instance above. -/
example : ∀ {e : Expr [] .int},
    infer [] rawAdd = some ⟨.int, e⟩ → Expr.erase e = rawAdd :=
  fun h => infer_erase rawAdd [] .int _ h

/-- (3) The accepted program evaluates to 10. -/
example : exprAdd.eval .nil = 10 := rfl

/-- (4) It compiles to 7 instructions. -/
example : compile exprAdd = some codeAdd := rfl

/-- (5) The VM runs those instructions to `.int 10`
    (fuel 7, stack bound 8, empty environment). -/
example : run 8 7 [] codeAdd = .inl (.ok (.int 10)) := rfl

/-- (6) The general link, applied: the compile step carries an
    execution guarantee for any initial stack. -/
theorem compileAdd_guarantee :
    ∃ m fuel, ∀ s : List Value, ∃ fuel',
      exec (m + s.length) [] fuel codeAdd s = .cont (.int 10 :: s) fuel' := by
  have henv : envValues (Env.nil : Env []) = some ([] : List Value) := rfl
  have hcomp : compile exprAdd = some codeAdd := rfl
  have hval : valueOf .int (exprAdd.eval .nil) = some (.int 10) := rfl
  exact compile_correct exprAdd .nil henv hcomp hval

/-- The bundled chain: submission, typed expression, evaluation,
    compilation, VM run, and the general execution guarantee. -/
theorem endToEnd_add :
    ∃ (e : Expr [] .int) (code : List Instr),
      infer [] rawAdd = some ⟨.int, e⟩ ∧
      Expr.erase e = rawAdd ∧
      e.eval .nil = 10 ∧
      compile e = some code ∧
      run 8 7 [] code = .inl (.ok (.int 10)) ∧
      ∃ m fuel, ∀ s : List Value, ∃ fuel',
        exec (m + s.length) [] fuel code s = .cont (.int 10 :: s) fuel' := by
  refine ⟨exprAdd, codeAdd, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact compileAdd_guarantee

#print axioms compileAdd_guarantee
#print axioms endToEnd_add

/-! ## Contrast pair `D'` (round 78; astra seq438)

    `D' = (1 + (2 + 3)) + 4`: same result (10), same compiled
    length (7 instructions), same max depth 3 per astra's postfix
    simulation -- but a DIFFERENT instruction list. The compile
    step itself rejects cross-wiring: `D`'s submission does not
    compile to `D'`'s code, and vice versa. This is the check a
    matcher performs when it binds compiled code to a submission:
    result / length / depth agreement is not enough, the code
    must be the code of THAT submission.
-/

/-- The contrast submission: `(1 + (2 + 3)) + 4` as untyped `Raw`. -/
def rawAdd' : Raw :=
  .add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) (.litInt 4)

/-- The same program as a typed expression. -/
def exprAdd' : Expr [] .int :=
  .add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) (.litInt 4)

/-- The compiled instruction list: 7 instructions, different order
    from `codeAdd` (the inner `+` binds 2+3 before 1 is added). -/
def codeAdd' : List Instr :=
  [.pushInt 1, .pushInt 2, .pushInt 3, .add, .add, .pushInt 4, .add]

/-- (1') The checker accepts `D'`, at type `.int`. -/
example : infer [] rawAdd' = some ⟨.int, exprAdd'⟩ := rfl

/-- (2') What was accepted IS what was submitted. -/
example : Expr.erase exprAdd' = rawAdd' := rfl

/-- (3') `D'` also evaluates to 10. -/
example : exprAdd'.eval .nil = 10 := rfl

/-- (4') `D'` compiles to its own 7 instructions. -/
example : compile exprAdd' = some codeAdd' := rfl

/-- (5') The VM runs `D'`'s code to `.int 10` as well. -/
example : run 8 7 [] codeAdd' = .inl (.ok (.int 10)) := rfl

/-- (6') The two compiled lists differ -- same length, same
    result, different code. -/
theorem codeAdd_ne_codeAdd' : codeAdd ≠ codeAdd' := by decide

/-- (7') Cross-wiring fails: `D`'s submission does not compile to
    `D'`'s code. -/
theorem compileAdd_ne_codeAdd' : compile exprAdd ≠ some codeAdd' := by
  have h : compile exprAdd = some codeAdd := rfl
  rw [h]
  intro hcontra
  exact codeAdd_ne_codeAdd' (Option.some.inj hcontra)

/-- (7'') Cross-wiring fails the other way: `D'`'s submission does
    not compile to `D`'s code. -/
theorem compileAdd'_ne_codeAdd : compile exprAdd' ≠ some codeAdd := by
  have h : compile exprAdd' = some codeAdd' := rfl
  rw [h]
  intro hcontra
  exact codeAdd_ne_codeAdd' (Option.some.inj hcontra).symm

/-- The bundled contrast: both submissions compile and run to 10,
    but their code differs and neither compiles to the other's code.
    A matcher binding code to a submission distinguishes them. -/
theorem compile_distinguishes_add_assoc :
    compile exprAdd = some codeAdd ∧
    compile exprAdd' = some codeAdd' ∧
    codeAdd ≠ codeAdd' ∧
    compile exprAdd ≠ some codeAdd' ∧
    compile exprAdd' ≠ some codeAdd ∧
    exprAdd.eval .nil = 10 ∧ exprAdd'.eval .nil = 10 ∧
    run 8 7 [] codeAdd = .inl (.ok (.int 10)) ∧
    run 8 7 [] codeAdd' = .inl (.ok (.int 10)) :=
  ⟨rfl, rfl, codeAdd_ne_codeAdd', compileAdd_ne_codeAdd',
    compileAdd'_ne_codeAdd, rfl, rfl, rfl, rfl⟩

#print axioms compile_distinguishes_add_assoc

end AxiomProofs.EndToEnd
