import AxiomLang.Core
import AxiomProofs.Soundness
import AxiomProofs.Checker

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
