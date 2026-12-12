import AxiomVM.DiagnoseSlots

/-! Lane 5 tests: the variable behind an `unbound_var` report (ANTITHESIS U-1). -/

open AxiomLang AxiomVM

-- the U-1 pair: the same report, told apart by the expression and slot map
def u1a : Expr [.int] .int := .var .zero
def u1b : Expr [.int, .int] .int := .var (.succ .zero)
example : lcompileE u1a [] = .error ⟨.unboundVar, []⟩ := rfl
example : lcompileE u1b [] = .error ⟨.unboundVar, []⟩ := rfl
example : varSlotsAt u1a [] [] = some (0, []) := rfl
example : varSlotsAt u1b [] [] = some (1, []) := rfl

-- deeper: env slots are not shifted, so the right operand still sees one slot
def u1c : Expr [.int, .int] .int := .add (.var .zero) (.var (.succ .zero))
example : lcompileE u1c [.env 0] = .error ⟨.unboundVar, [1]⟩ := rfl
example : varSlotsAt u1c [.env 0] [1] = some (1, [.env 0]) := rfl

-- inside a loop body: the accumulator slot, shifted once by the right operand
def u1d : Expr [.int, .int] .int :=
  .repeat (.litNat 2) (.lam (.add (.var .zero) (.var (.succ (.succ .zero))))) (.litInt 0)
example : lcompileE u1d [.env 0] = .error ⟨.unboundVar, [1, 0, 1]⟩ := rfl
example : varSlotsAt u1d [.env 0] [1, 0, 1] = some (2, [.stk 1, .env 0]) := rfl

-- the general theorem, instantiated
example : ∃ i ρ', varSlotsAt u1d [.env 0] [1, 0, 1] = some (i, ρ') ∧ ρ'.length ≤ i :=
  lcompileE_unbound_slot u1d [.env 0] (err := ⟨.unboundVar, [1, 0, 1]⟩) rfl rfl
