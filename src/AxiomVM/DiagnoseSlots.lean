import AxiomVM.Diagnose

/-!
# Which variable an `unbound_var` report refers to (lane 5)

`spec/ANTITHESIS.md` U-1: the `unbound_var` report carries a reason and a
path, but not the variable index or the slot map, so two different
programs can give the same report.  The report was never meant to stand
alone; this file proves that the report together with the input
expression and the initial slot map determines the variable and the
slot map in force at it, and that the slot map there really is too
short.

`varSlotsAt e ρ path` walks `path` the way `lcompileE` walks the tree,
updating the slot map exactly as `lcompileE` does on the way down
(`Slot.shift` for the right operand of a binary operator and for the
loop count, `.stk 0 :: _` for the loop body).  At a variable it returns
the variable's de Bruijn index and the slot map there.

`lcompileE_unbound_slot`: when `lcompileE e ρ` refuses with
`unbound_var` at `path`, `varSlotsAt e ρ path = some (i, ρ')` and
`ρ'.length ≤ i`.  This closes the item that `lcompileE_error_explained`
left unclaimed ("the slot map is short at that node").  Still not
claimed: that adding a slot there is enough for the whole program to
compile (only the first refusal in checking order is reported).
No definition in Diagnose.lean or Loop.lean is changed.
-/

namespace AxiomVM

open AxiomLang

/-- Variable index and slot map at `path`, following `lcompileE`. -/
def varSlotsAt : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → List Slot → List Nat →
    Option (Nat × List Slot)
  | _, _, .var x, ρ, [] => some (x.index, ρ)
  | _, _, .ite c _ _, ρ, 0 :: p => varSlotsAt c ρ p
  | _, _, .ite _ t _, ρ, 1 :: p => varSlotsAt t ρ p
  | _, _, .ite _ _ e, ρ, 2 :: p => varSlotsAt e ρ p
  | _, _, .add a _, ρ, 0 :: p => varSlotsAt a ρ p
  | _, _, .add _ b, ρ, 1 :: p => varSlotsAt b (ρ.map Slot.shift) p
  | _, _, .sub a _, ρ, 0 :: p => varSlotsAt a ρ p
  | _, _, .sub _ b, ρ, 1 :: p => varSlotsAt b (ρ.map Slot.shift) p
  | _, _, .mul a _, ρ, 0 :: p => varSlotsAt a ρ p
  | _, _, .mul _ b, ρ, 1 :: p => varSlotsAt b (ρ.map Slot.shift) p
  | _, _, .lt a _, ρ, 0 :: p => varSlotsAt a ρ p
  | _, _, .lt _ b, ρ, 1 :: p => varSlotsAt b (ρ.map Slot.shift) p
  | _, _, .eqNat a _, ρ, 0 :: p => varSlotsAt a ρ p
  | _, _, .eqNat _ b, ρ, 1 :: p => varSlotsAt b (ρ.map Slot.shift) p
  | _, _, .repeat c _ _, ρ, 0 :: p => varSlotsAt c (ρ.map Slot.shift) p
  | _, _, .repeat _ (.lam body) _, ρ, 1 :: 0 :: p =>
      varSlotsAt body (.stk 0 :: ρ.map Slot.shift) p
  | _, _, .repeat _ _ i, ρ, 2 :: p => varSlotsAt i ρ p
  | _, _, _, _, _ => none

/-- Predicate form of the conclusion, so the induction can carry it
    through `CompileError.under`. -/
def UnboundSlot {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (ρ : List Slot)
    (path : List Nat) : Prop :=
  ∃ i ρ', varSlotsAt e ρ path = some (i, ρ') ∧ ρ'.length ≤ i

theorem lcompileE_unbound_slot : ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (ρ : List Slot) {err : CompileError}, lcompileE e ρ = .error err →
    err.reason = .unboundVar → UnboundSlot e ρ err.path
  | _, _, .litNat _, _, _, h, _ => by simp [lcompileE] at h
  | _, _, .litInt _, _, _, h, _ => by simp [lcompileE] at h
  | _, _, .litBool _, _, _, h, _ => by simp [lcompileE] at h
  | _, τ, .var x, ρ, _, h, hr => by
      simp only [lcompileE] at h
      split at h
      · cases hx : ρ[x.index]? with
        | none =>
            simp only [hx] at h; cases h
            exact ⟨x.index, ρ, rfl, List.getElem?_eq_none_iff.mp hx⟩
        | some sl => cases sl <;> simp [hx] at h
      · cases h; cases hr
  | _, _, .lam _, _, _, h, hr => by
      simp only [lcompileE] at h; cases h; cases hr
  | _, _, .app _ _, _, _, h, hr => by
      simp only [lcompileE] at h; cases h; cases hr
  | _, _, .ite c t e, ρ, _, h, hr => by
      simp only [lcompileE] at h
      cases hc : lcompileE c ρ <;> cases ht : lcompileE t ρ <;> cases he : lcompileE e ρ <;>
        simp only [hc, ht, he] at h <;> cases h
      all_goals first
        | exact lcompileE_unbound_slot c ρ hc hr
        | exact lcompileE_unbound_slot t ρ ht hr
        | exact lcompileE_unbound_slot e ρ he hr
  | _, _, .add a b, ρ, _, h, hr => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact lcompileE_unbound_slot a ρ ha hr
        | exact lcompileE_unbound_slot b _ hb hr
  | _, _, .sub a b, ρ, _, h, hr => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact lcompileE_unbound_slot a ρ ha hr
        | exact lcompileE_unbound_slot b _ hb hr
  | _, _, .mul a b, ρ, _, h, hr => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact lcompileE_unbound_slot a ρ ha hr
        | exact lcompileE_unbound_slot b _ hb hr
  | _, _, .lt a b, ρ, _, h, hr => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact lcompileE_unbound_slot a ρ ha hr
        | exact lcompileE_unbound_slot b _ hb hr
  | _, _, .eqNat a b, ρ, _, h, hr => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact lcompileE_unbound_slot a ρ ha hr
        | exact lcompileE_unbound_slot b _ hb hr
  | _, τ, .repeat count (.lam body) init, ρ, _, h, hr => by
      simp only [lcompileE] at h
      split at h
      · cases hi : lcompileE init ρ <;> cases hc : lcompileE count (ρ.map Slot.shift) <;>
          cases hb : lcompileE body (.stk 0 :: ρ.map Slot.shift) <;>
          simp only [hi, hc, hb] at h <;> cases h
        all_goals first
          | exact lcompileE_unbound_slot init ρ hi hr
          | exact lcompileE_unbound_slot count _ hc hr
          | exact lcompileE_unbound_slot body _ hb hr
      · cases h; cases hr
  | _, _, .repeat _ (.var _) _, _, _, h, hr => by
      simp only [lcompileE] at h; cases h; cases hr
  | _, _, .repeat _ (.app _ _) _, _, _, h, hr => by
      simp only [lcompileE] at h; cases h; cases hr
  | _, _, .repeat _ (.ite _ _ _) _, _, _, h, hr => by
      simp only [lcompileE] at h; cases h; cases hr
  | _, _, .repeat _ (.repeat _ _ _) _, _, _, h, hr => by
      simp only [lcompileE] at h; cases h; cases hr

/-- The index is the one `lcompileE` looked up: at the reported node the
    lookup `ρ'[i]?` is `none`. -/
theorem lcompileE_unbound_lookup {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (ρ : List Slot) {err : CompileError} (h : lcompileE e ρ = .error err)
    (hr : err.reason = .unboundVar) :
    ∃ i ρ', varSlotsAt e ρ err.path = some (i, ρ') ∧ ρ'[i]? = none := by
  obtain ⟨i, ρ', hv, hl⟩ := lcompileE_unbound_slot e ρ h hr
  exact ⟨i, ρ', hv, List.getElem?_eq_none_iff.mpr hl⟩

end AxiomVM
