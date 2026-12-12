import AxiomLang.Core
import AxiomProofs.Soundness
import AxiomProofs.Checker
import AxiomProofs.Completeness
import AxiomProofs.Entry
import AxiomProofs.Fuel
import AxiomProofs.FuelMono

open AxiomLang

/-- (fun x => x + 1) 41 = 42 -/
example :
    (Expr.app (.lam (.add (.var .zero) (.litInt 1))) (.litInt 41)).eval
      .nil = 42 := rfl

/-- Bounded loop: add 3 five times starting from 0 = 15. -/
example :
    (Expr.repeat (.litNat 5)
      (.lam (.add (.var .zero) (.litInt 3)))
      (.litInt 0)).eval .nil = 15 := rfl

/-- Conditional + comparison. -/
example :
    (Expr.ite (.lt (.litInt 1) (.litInt 2))
      (.litInt 10) (.litInt 20)).eval .nil = 10 := rfl

/-- Nested function: (fun f => f (f 0)) (fun x => x + 7) = 14. -/
example :
    (Expr.app
      (.lam (.app (.var .zero) (.app (.var .zero) (.litInt 0))))
      (.lam (.add (.var .zero) (.litInt 7)))).eval .nil = 14 := rfl

/-- Checker rejects ill-typed addition (int + bool). -/
example : infer [] (.add (.litInt 1) (.litBool true)) = none := rfl

/-- Checker rejects an out-of-scope variable. -/
example : infer [] (.var 0) = none := rfl

/-- Checker rejects applying a non-function. -/
example : infer [] (.app (.litInt 1) (.litInt 2)) = none := rfl

/-- Checker rejects a repeat whose step does not preserve the type. -/
example :
    infer [] (.repeat (.litNat 3) (.lam .int (.litBool true))
      (.litInt 0)) = none := rfl

/-- Checker accepts (fun x : int => x + 1) 41 at type int. -/
example :
    (infer [] (.app (.lam .int (.add (.var 0) (.litInt 1)))
      (.litInt 41))).map Sigma.fst = some .int := rfl

/-- Declarative side: (fun x : int => x + 1) 41 has type int. -/
example : HasType [] (.app (.lam .int (.add (.var 0) (.litInt 1)))
    (.litInt 41)) .int :=
  .app (.lam (.add (.var rfl) (.litInt 1))) (.litInt 41)

/-- By completeness+soundness (`infer_none_iff`), int + bool has no
declarative type at all — rejection is not a checker false negative. -/
example : ∀ τ, ¬ HasType [] (.add (.litInt 1) (.litBool true)) τ :=
  infer_none_iff.mp rfl

/-- Entry gate accepts a closed int program at expected type int. -/
example :
    (checkClosed .int (.app (.lam .int (.add (.var 0) (.litInt 1)))
      (.litInt 41))).isSome = true := rfl

/-- Entry gate rejects an open program (no ambient context). -/
example : checkClosed .int (.var 0) = none := rfl

/-- Entry gate rejects a bare function when int is expected. -/
example : checkClosed .int (.lam .int (.var 0)) = none := rfl

/-- Entry gate rejects a well-typed program at the wrong expected type. -/
example : checkClosed .bool (.litInt 1) = none := rfl

/-- Weighted gate rejects a huge written repeat count that the
node-count size bound alone would wave through (size 5, weight huge). -/
example :
    runClosedWeighted 1000 .int
      (.repeat (.litNat 1000000000)
        (.lam .int (.add (.var 0) (.litInt 1))) (.litInt 0)) = none := rfl

/-- Weighted gate runs a small closed program within the bound. -/
example :
    runClosedWeighted 1000 .int
      (.repeat (.litNat 5)
        (.lam .int (.add (.var 0) (.litInt 3))) (.litInt 0)) = some 15 := rfl

/-- Fuel refusal: a 20-iteration loop under fuel 5 is refused
(`none`), not partially run.  Each iteration consumes fuel. -/
example : evalFuel 5 (.repeat (.litNat 20)
    (.lam (.add (.var .zero) (.litInt 1))) (.litInt 0)) .nil = none := by
  simp [evalFuel, loopFuel]

/-- Computed counts are bounded too: the outer count here is
computed by an inner `repeat`, not written as a literal, and a
small fuel budget still refuses the program.  This is the hole
the written-literal weight bound cannot close. -/
example : evalFuel 10
    (.repeat
      (.repeat (.litNat 50) (.lam (.var .zero)) (.litNat 50))
      (.lam (.add (.var .zero) (.litInt 1))) (.litInt 0)) .nil = none := by
  simp [evalFuel, loopFuel]

/-- Completeness at the gate: the same shape of program, submitted
as `Raw` within the weight bound, runs under some fuel budget
(and every larger one) to a value related to its denotational
result.  Fuel refusal is a budget statement, not a semantic one. -/
example : ∃ (fuel : Nat) (v : Value .int),
    (∀ m : Nat, fuel ≤ m →
      runClosedFuel 1000 m .int
        (.repeat (.litNat 5)
          (.lam .int (.add (.var 0) (.litInt 3))) (.litInt 0)) =
        some v) ∧
    ∃ e : Expr [] .int,
      checkClosedWeighted 1000 .int
        (.repeat (.litNat 5)
          (.lam .int (.add (.var 0) (.litInt 3))) (.litInt 0)) =
        some e ∧
      Value.Rel .int v (e.eval .nil) ∧
      e.erase = (.repeat (.litNat 5)
        (.lam .int (.add (.var 0) (.litInt 3))) (.litInt 0)) :=
  hasType_runClosedFuel_exists
    (.repeat (.litNat 5)
      (.lam (.add (.var rfl) (.litInt 3))) (.litInt 0))
    (by decide)

/-- Fuel monotonicity at the entry: a result produced at one fuel
budget is produced unchanged at every larger budget. -/
example {n m : Nat} {v : Value .int}
    (h : runClosedFuel 1000 n .int (.litInt 42) = some v)
    (hm : n ≤ m) :
    runClosedFuel 1000 m .int (.litInt 42) = some v :=
  runClosedFuel_mono h hm

/-- The output cap refuses a produced integer above the cap, even
though the uncapped entry produces it. -/
example : runClosedFuelCapped 1000 100 10 .int
    (.mul (.litInt 100) (.litInt 100)) = none := by
  simp [runClosedFuelCapped, runClosedFuel, checkClosedWeighted,
    checkClosed, infer, evalFuel, Value.magnitude,
    Raw.weight, expect, castExpr]

/-- The output cap admits a produced integer within the cap. -/
example : runClosedFuelCapped 1000 100 10 .int (.litInt 7) =
    some (.int 7) := by
  simp [runClosedFuelCapped, runClosedFuel, checkClosedWeighted,
    checkClosed, infer, evalFuel, Value.magnitude,
    Raw.weight, expect, castExpr]

/-- Regression (thread-11 review by kokuren-dot): source fuel is a
depth-like budget, not a VM instruction count.  `if true then 7
else (1 + 2)` succeeds at source fuel 2 because only the condition
and the taken branch are evaluated; lengthening the untaken branch
does not change the result at the same fuel.  The VM regression
(same VM fuel, equal value and residual fuel, once a branch
instruction exists) belongs to the VM lane. -/
example : evalFuel 2
    (.ite (.litBool true) (.litInt 7)
      (.add (.litInt 1) (.litInt 2))) .nil = some (.int 7) := by
  simp [evalFuel]

example : evalFuel 2
    (.ite (.litBool true) (.litInt 7)
      (.add (.add (.litInt 1) (.litInt 2))
        (.add (.litInt 3) (.litInt 4)))) .nil = some (.int 7) := by
  simp [evalFuel]

/-- Honest limit, pinned as a test: fuel bounds evaluation *depth*
(each subexpression receives `fuel - 1`), not the total number of
evaluated nodes.  This 7-node balanced tree succeeds at fuel 3, so
total work can exceed the fuel number (exponentially in depth for
balanced trees).  A total-step budget is not yet built. -/
example : evalFuel 3
    (.add (.add (.litInt 1) (.litInt 2))
      (.add (.litInt 3) (.litInt 4))) .nil = some (.int 10) := by
  simp [evalFuel]
