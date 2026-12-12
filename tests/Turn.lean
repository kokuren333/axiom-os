import AxiomVM.Turn

/-! Lane 5 tests: one public turn over the resumable loop VM
(thread 13 seq 6 and seq 9 host contract). -/

open AxiomLang AxiomVM AxiomVM.TurnModel

def sum5 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)
def sum5Code : List LInstr := (lcompile sum5 (topSlots 0)).getD []

def p0 : Snapshot := ⟨7, -1⟩
def t0 (cap : Nat) : Turn := start p0 cap sum5Code

-- whole budget at once: committed, turn advanced by one, value 15
example : (oneShot 3 [] p0 33 sum5Code).publicSnapshot = ⟨8, 15⟩ := rfl
example : (oneShot 3 [] p0 33 sum5Code).status = .committed := rfl
-- the frame that finishes is charged in full (conservative: its unused
-- fuel is not returned to the turn's budget)
example : (oneShot 3 [] p0 40 sum5Code).fuelLeft = 0 := rfl

-- split into frames: same public result
example : (advanceAll 3 [] [10, 10, 13] (t0 33)).publicSnapshot = ⟨8, 15⟩ := rfl
example : (advanceAll 3 [] [10, 10, 13] (t0 33)).status = .committed := rfl
example : (advanceAll 3 [] (List.replicate 33 1) (t0 33)).publicSnapshot = ⟨8, 15⟩ := rfl
-- empty frames change nothing
example : (advanceAll 3 [] [0, 0, 33, 0] (t0 33)).publicSnapshot = ⟨8, 15⟩ := rfl

-- mid-turn: the start snapshot is still public and the turn is pending
example : (advanceAll 3 [] [10, 10] (t0 33)).publicSnapshot = p0 := rfl
example : (advanceAll 3 [] [10, 10] (t0 33)).status = .pending := rfl
example : (advanceAll 3 [] [10, 10] (t0 33)).fuelLeft = 13 := rfl

-- requests above the remaining budget are cut: the budget is never refilled
example : (advanceAll 3 [] [100] (t0 32)).status = .exhausted := rfl
example : (advanceAll 3 [] [100] (t0 32)).publicSnapshot = p0 := rfl
example : (advanceAll 3 [] [20, 20] (t0 32)).status = .exhausted := rfl
example : (advanceAll 3 [] [20, 20] (t0 32)).fuelLeft = 0 := rfl

-- no double commit: further frames after a commit change nothing
example : (advanceAll 3 [] [33, 5, 5] (t0 40)).publicSnapshot = ⟨8, 15⟩ := rfl
example : (advanceAll 3 [] [33, 5, 5] (t0 40)).fuelLeft = 7 := rfl

-- cancel mid-turn: the public snapshot stays, and later frames do nothing
example : (advanceAll 3 [] [5] (cancel (advanceAll 3 [] [10] (t0 33)))).publicSnapshot = p0 := rfl
example : (advanceAll 3 [] [5] (cancel (advanceAll 3 [] [10] (t0 33)))).status = .cancelled := rfl

-- a trap is settled and never published
example : (advanceAll 2 [] [5, 5] (t0 33)).status = .trapped := rfl
example : (advanceAll 2 [] [5, 5] (t0 33)).publicSnapshot = p0 := rfl

-- the general theorems, instantiated
example (rs : List Nat) (h : (advanceAll 3 [] rs (t0 33)).work = none) :
    (advanceAll 3 [] rs (t0 33)).publicSnapshot = ⟨8, 15⟩ :=
  (advanceAll_settled_eq_oneShot 3 [] p0 33 sum5Code rs h).1
example (rs : List Nat) :
    (advanceAll 3 [] rs (t0 33)).publicSnapshot = p0 ∨
      (advanceAll 3 [] rs (t0 33)).publicSnapshot = ⟨8, 15⟩ :=
  advanceAll_publicSnapshot 3 [] p0 33 sum5Code rs
example (rs : List Nat) : (advanceAll 3 [] rs (t0 33)).fuelLeft ≤ 33 :=
  advanceAll_fuelLeft_le_cap 3 [] p0 33 sum5Code rs

/-! ### Session: `maxStack` and `env` fixed at `begin` (thread 13 seq 11, point 3) -/

def s0 (maxStack cap : Nat) : Session := «begin» maxStack [] p0 cap sum5Code

example : ((s0 3 33).advanceAll [10, 10, 13]).turn.status = .committed := rfl
example : ((s0 3 33).advanceAll [10, 10, 13]).turn.publicSnapshot = ⟨8, 15⟩ := rfl
example : ((s0 3 33).advanceAll [10, 10]).turn.status = .pending := rfl
-- the stack limit chosen at begin is the one every frame runs under
example : ((s0 2 33).advanceAll [5, 5]).turn.status = .trapped := rfl
example : ((s0 2 33).advanceAll [5, 5]).maxStack = 2 := rfl
example : (((s0 3 33).advanceAll [5]).cancel.advanceAll [5]).turn.publicSnapshot = p0 := rfl

example (rs : List Nat) :
    ((s0 3 33).advanceAll rs).maxStack = 3 ∧ ((s0 3 33).advanceAll rs).env = [] :=
  Session.params_fixed rs (s0 3 33)
example (rs : List Nat) (h : ((s0 3 33).advanceAll rs).turn.work = none) :
    ((s0 3 33).advanceAll rs).turn.publicSnapshot = ⟨8, 15⟩ :=
  (Session.settled_eq_oneShot 3 [] p0 33 sum5Code rs h).1
