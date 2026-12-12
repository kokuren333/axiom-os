import AxiomProofs.BranchSteps

/-! # Charge table between source total steps and jump-VM fuel (lane 5)

Both bounds of `AxiomVM.cost_bounds` are attained, and the boundary
example from thread 11 seq 10 is checked on both sides. -/

open AxiomLang AxiomVM

/-- Straight-line code: `bcost = pathNodes` (lower bound tight). -/
def straight : Expr [] .int := .add (.litInt 1) (.mul (.litInt 2) (.litInt 3))

example : pathNodes straight .nil = 5 := rfl
example : bcost straight .nil = 5 := rfl

/-- A chain of taken `then` branches with literal conditions:
`2 * bcost + 1 = 3 * pathNodes` (upper bound tight). -/
def chain : Expr [] .int :=
  .ite (.litBool true)
    (.ite (.litBool true) (.ite (.litBool true) (.litInt 7) (.litInt 0)) (.litInt 0))
    (.litInt 0)

example : pathNodes chain .nil = 7 := rfl
example : bcost chain .nil = 10 := rfl
example : 2 * bcost chain .nil + 1 = 3 * pathNodes chain .nil := rfl

/-- Thread 11 seq 10: `if true then 7 else (1 + 2)`.  Source total
steps: 3 (budget 2 refused, 3 accepted).  Jump VM: 4 (fuel 3 runs
out, 4 succeeds).  `3 * 3 / 2 = 4` is exactly enough. -/
def small : Expr [] .int := .ite (.litBool true) (.litInt 7) (.add (.litInt 1) (.litInt 2))

private def asInt : Option (AxiomLang.Value .int) → Option Int
  | some (.int n) => some n
  | none => none

example : pathNodes small .nil = 3 := rfl
example : bcost small .nil = 4 := rfl
example : asInt ((evalSteps 2 small .nil).map Prod.fst) = none := by
  simp [small, asInt, evalSteps]
example : asInt ((evalSteps 3 small .nil).map Prod.fst) = some 7 := by
  simp [small, asInt, evalSteps]
example : brun 4 (3 * 3 / 2) [] ((bcompile small).getD []) = .cont [.int 7] 0 := rfl
example : brun 4 3 [] ((bcompile small).getD []) = .outOfFuel := rfl

/-- The chain: source needs 7, VM needs 10 = 3 * 7 / 2. -/
example : asInt ((evalSteps 6 chain .nil).map Prod.fst) = none := by
  simp [chain, asInt, evalSteps]
example : asInt ((evalSteps 7 chain .nil).map Prod.fst) = some 7 := by
  simp [chain, asInt, evalSteps]
example : brun 4 (3 * 7 / 2) [] ((bcompile chain).getD []) = .cont [.int 7] 0 := rfl
example : brun 4 9 [] ((bcompile chain).getD []) = .outOfFuel := rfl

/-! ### Composition with the magnitude cap (thread 11 seq 32)

`if true then 1 else (-3) * 2` at cap 3: the untaken product `-6`
exceeds the cap, but the taken path stays within it, so `evalBounded`
succeeds and `bounded_to_jump_vm` gives the jump-VM run.  The converse
fails: `if false then 1 else (-3) * 2` is refused at cap 3 while the
jump VM (which has no magnitude cap) still computes `-6`. -/
def capOk : Expr [] .int :=
  .ite (.litBool true) (.litInt 1) (.mul (.litInt (-3)) (.litInt 2))
def capBad : Expr [] .int :=
  .ite (.litBool false) (.litInt 1) (.mul (.litInt (-3)) (.litInt 2))

example : asInt ((evalBounded 3 3 capOk .nil).map Prod.fst) = some 1 := by
  simp [capOk, asInt, evalBounded, checkMagnitude, AxiomLang.Value.magnitude]
example : asInt ((evalBounded 3 2 capOk .nil).map Prod.fst) = none := by
  simp [capOk, asInt, evalBounded, checkMagnitude, AxiomLang.Value.magnitude]
example : brun 4 (3 * 3 / 2) [] ((bcompile capOk).getD []) = .cont [.int 1] 0 := rfl
example : asInt ((evalBounded 3 10 capBad .nil).map Prod.fst) = none := by
  simp [capBad, asInt, evalBounded, checkMagnitude, AxiomLang.Value.magnitude, checkedMul]
example : asInt ((evalBounded 6 10 capBad .nil).map Prod.fst) = some (-6) := by
  simp [capBad, asInt, evalBounded, checkMagnitude, AxiomLang.Value.magnitude, checkedMul]
example : brun 4 5 [] ((bcompile capBad).getD []) = .cont [.int (-6)] 0 := rfl
