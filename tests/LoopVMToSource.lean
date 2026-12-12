import AxiomProofs.LoopVMToSource

/-! # Loop-VM fuel ⇒ source budget (lane 5)

`lsteps` is the exact source total-step cost of the path taken;
`lsteps ≤ 2 * lcost` (`lsteps_le_lcost`) and
`lcost + 1 ≤ 2 * lsteps` (`lcost_lsteps_bounds`). -/

open AxiomLang AxiomVM

def idLoopN (n : Nat) : Expr [] .int :=
  .repeat (.litNat n) (.lam (.var .zero)) (.litInt 0)

def sum5 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)

-- a branch inside the loop body: only the taken side is counted
def branchy : Expr [] .int :=
  .repeat (.litNat 3)
    (.lam (.ite (.lt (.var .zero) (.litInt 2)) (.add (.var .zero) (.litInt 1)) (.var .zero)))
    (.litInt 0)

private def ok : Option (AxiomLang.Value .int × {r : Nat // r ≤ b}) → Bool
  | some _ => true
  | none => false

-- exact source cost: the identity loop is 2n + 4
example : lsteps (idLoopN 7) .nil = 2 * 7 + 4 := rfl
example : lsteps (idLoopN 0) .nil = 4 := rfl
example : lcost (idLoopN 0) .nil = 3 := rfl
example : ok (evalSteps 17 (idLoopN 7) .nil) = false := by simp [idLoopN, ok, evalSteps, loopSteps, Var.lookupV]
example : ok (evalSteps 18 (idLoopN 7) .nil) = true := by simp [idLoopN, ok, evalSteps, loopSteps, Var.lookupV]

-- sum5: 5 iterations of a 3-node body: 4 + 5 * 4 = 24 source steps, 33 VM fuel
example : lsteps sum5 .nil = 24 := rfl
example : lcost sum5 .nil = 33 := rfl
example : ok (evalSteps 23 sum5 .nil) = false := by simp [sum5, ok, evalSteps, loopSteps, Var.lookupV]
example : ok (evalSteps 24 sum5 .nil) = true := by simp [sum5, ok, evalSteps, loopSteps, Var.lookupV]

-- branchy: the condition is true for 0 and 1, false for 2
example : branchy.eval .nil = 2 := rfl
example : lsteps branchy .nil = 26 := rfl
example : lcost branchy .nil = 33 := rfl
example : ok (evalSteps 25 branchy .nil) = false := by
  simp [branchy, ok, evalSteps, loopSteps, Var.lookupV]
example : ok (evalSteps 26 branchy .nil) = true := by
  simp [branchy, ok, evalSteps, loopSteps, Var.lookupV]

-- both bounds on the examples
example : lsteps sum5 .nil ≤ 2 * lcost sum5 .nil ∧ lcost sum5 .nil + 1 ≤ 2 * lsteps sum5 .nil := by
  decide
example : lsteps branchy .nil ≤ 2 * lcost branchy .nil ∧
    lcost branchy .nil + 1 ≤ 2 * lsteps branchy .nil := by decide

-- the theorem, instantiated: VM fuel 33 means source budget 66 suffices
example : lrun 3 33 [] ((lcompile sum5 (topSlots 0)).getD []) = .cont [.int 15] 0 := rfl
example : ∃ (v : AxiomLang.Value .int) (r : {r : Nat // r ≤ 2 * 33}),
    evalSteps (2 * 33) sum5 .nil = some (v, r) :=
  loop_vm_to_source_budget sum5 .nil rfl rfl rfl (maxStack := 3) (by decide) (F' := 0) rfl
