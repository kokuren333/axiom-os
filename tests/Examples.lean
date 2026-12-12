import AxiomLang.Core
import AxiomProofs.Soundness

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
