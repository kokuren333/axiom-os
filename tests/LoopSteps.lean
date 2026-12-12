import AxiomProofs.LoopSteps

/-! # Loop charge table: source steps vs loop-VM fuel (lane 5)

`lcost e env + 1 ≤ 2 * (consumed source steps)` (`lcost_le_steps`).
The identity loop shows the coefficient 2 is the right one: its
VM fuel is `4n + 3` and its source cost `2n + 4`, so the ratio tends
to 2 (thread 11 seq 36 is `n = 7`). -/

open AxiomLang AxiomVM

def idLoopN (n : Nat) : Expr [] .int :=
  .repeat (.litNat n) (.lam (.var .zero)) (.litInt 0)

private def ok : Option (AxiomLang.Value .int × {r : Nat // r ≤ b}) → Bool
  | some _ => true
  | none => false

example : lcost (idLoopN 7) .nil = 4 * 7 + 3 := rfl
example : lcost (idLoopN 20) .nil = 4 * 20 + 3 := rfl
example : ok (evalSteps 17 (idLoopN 7) .nil) = false := by simp [idLoopN, ok, evalSteps, loopSteps]
example : ok (evalSteps 18 (idLoopN 7) .nil) = true := by simp [idLoopN, ok, evalSteps, loopSteps]
example : ok (evalSteps 43 (idLoopN 20) .nil) = false := by simp [idLoopN, ok, evalSteps, loopSteps]
example : ok (evalSteps 44 (idLoopN 20) .nil) = true := by simp [idLoopN, ok, evalSteps, loopSteps]
-- transfer at the minimal source budget: fuel 2 * 18 = 36 >= 31
example : lrun 2 (2 * 18) [] ((lcompile (idLoopN 7) (topSlots 0)).getD []) =
    .cont [.int 0] 5 := rfl
-- 2 * 44 = 88 >= 83
example : lrun 2 (2 * 44) [] ((lcompile (idLoopN 20) (topSlots 0)).getD []) =
    .cont [.int 0] 5 := rfl

/-- `lcost + 1 = 2 * steps` is attained by a single variable or literal. -/
example : lcost (Expr.litInt (Γ := []) 4) .nil + 1 = 2 * 1 := rfl
example : ok (evalSteps 1 (Expr.litInt (Γ := []) 4) .nil) = true := by simp [ok, evalSteps]
