import AxiomProofs.TickSlices

/-! Lane 5 tests: quantum split independence lifted to `tick` (research (27)). -/

open AxiomVM AxiomVM.Kernel

def proc (pid : Nat) (code : List Instr) (maxStack : Nat := 4) : Process :=
  { pid, code, env := [], stack := [], caps := [], maxStack }

-- (1 + 2) * 3 = 9 (5 instructions), 7 - 10 = -3 (3 instructions), and one that overflows
def p1 : Process := proc 1 [.pushInt 1, .pushInt 2, .add, .pushInt 3, .mul]
def p2 : Process := proc 2 [.pushInt 7, .pushInt 10, .sub]
def p3 : Process := proc 3 [.pushInt 1, .pushInt 2] 1

def st0 : KernelState := { ready := [p1, p2, p3], finished := [], trapped := [], boxes := [] }

-- quanta of 1, of 5, and a mixed sequence: same results, different completion order
example : (runQuanta (List.replicate 12 1) st0).finished = [(1, [.int 9]), (2, [.int (-3)])] := rfl
example : (runQuanta [5, 5, 5] st0).finished = [(2, [.int (-3)]), (1, [.int 9])] := rfl
example : (runQuanta [2, 0, 4, 1, 3, 2, 2] st0).finished.length = 2 := rfl
example : (2, [Value.int (-3)]) ∈ (runQuanta [2, 0, 4, 1, 3, 2, 2] st0).finished := by decide
example : (1, [Value.int 9]) ∈ (runQuanta [2, 0, 4, 1, 3, 2, 2] st0).finished := by decide
example : (runQuanta (List.replicate 12 1) st0).trapped.map Prod.fst = [3] := rfl
example : (runQuanta [5, 5, 5] st0).trapped.map Prod.fst = [3] := rfl
example : (runQuanta (List.replicate 12 1) st0).ready = [] := rfl

-- the general theorem, instantiated: any two quantum sequences agree on pid 1
example (ks₁ ks₂ : List Nat) (s₁ s₂ : List Value)
    (h₁ : (1, s₁) ∈ (runQuanta ks₁ st0).finished)
    (h₂ : (1, s₂) ∈ (runQuanta ks₂ st0).finished) : s₁ = s₂ :=
  (schedule_independent st0 (by decide) rfl rfl ks₁ ks₂ 1).1 s₁ s₂ h₁ h₂
example (k n : Nat) : runTicks k n st0 = runQuanta (List.replicate n k) st0 :=
  runTicks_eq_runQuanta k n st0

-- from a state with earlier records (pid 9 finished, pid 8 trapped): PidsFresh holds
def stOld : KernelState :=
  { ready := [p1, p2, p3], finished := [(9, [.int 0])], trapped := [(8, .stackUnderflow)], boxes := [] }
example : PidsFresh stOld := by unfold PidsFresh stOld; decide
-- a reused pid breaks it
example : ¬ PidsFresh { stOld with finished := [(1, [.int 0])] } := by
  unfold PidsFresh stOld; decide
-- agreement for a ready pid, from the non-empty state
example (ks₁ ks₂ : List Nat) (s₁ s₂ : List Value)
    (h₁ : (2, s₁) ∈ (runQuanta ks₁ stOld).finished)
    (h₂ : (2, s₂) ∈ (runQuanta ks₂ stOld).finished) : s₁ = s₂ :=
  (schedule_independent_fresh stOld (by unfold PidsFresh stOld; decide) ks₁ ks₂ 2
    (by decide)).1 s₁ s₂ h₁ h₂
-- pid 9 keeps exactly its old record under any run
example (ks : List Nat) (s : List Value) :
    (9, s) ∈ (runQuanta ks stOld).finished ↔ (9, s) ∈ stOld.finished :=
  (schedule_outside_ready stOld ks 9 (by decide)).1 s
example : (runQuanta [5, 5, 5] stOld).finished = [(2, [.int (-3)]), (1, [.int 9]), (9, [.int 0])] := rfl
-- a budget-capped run is some quantum sequence
example (q t b : Nat) : ∃ ks, (runBudget q t b stOld).1 = runQuanta ks stOld :=
  runBudget_eq_runQuanta q t b stOld
