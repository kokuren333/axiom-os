import AxiomProofs.Entry
import AxiomVM.VM

/-!
# Charge table: weighted gate → select-VM fuel (R18-1 / R18-2)

Lane 1.  Lane 3 round 18 (`spec/ANTITHESIS.md` §V) showed the
`evalSteps` total-step budget does not bind the select VM's
instruction fuel:

* R18-1: `ite true 0 (1 + (2 + 3))` is accepted by `evalSteps`
  at budget 3 (three nodes on the taken path) but `compile` emits
  8 instructions — the untaken branch is compiled too — so fuel 3
  runs `outOfFuel` on the select VM.
* R18-2: `ite true 0 1` traps `stackOverflow` at `maxStack` 2 on
  the select VM (condition, then-value and else-value are all
  pushed) while the branch VM succeeds; the proved untaken-branch
  independence theorems are about the branch VM, not the execution
  path the kernel actually uses.

This file connects the *weighted gate* to the select VM instead of
the step budget.  No theorem ever claimed `budget = VM fuel`, so
nothing here repairs a broken theorem; it closes the gap for a
consumer that wants a gate-fixed number bounding VM fuel:

* `compile_length_le_erase_size`: compiled code length is at most
  the erased program's node count — one instruction per node at
  most, since `ite` and each binary operator add exactly one
  instruction on top of their children.
* `compile_length_le_erase_weight`: hence at most the program's
  weight (`Raw.size_le_weight`).
* `weighted_gate_to_select_vm`: a program accepted by the weighted
  gate (`checkClosedWeighted`) that compiles runs on the select VM
  with the budget pair from `AxiomVM.budget`, and the fuel part of
  that pair is at most the gate-fixed `maxWeight`.  The full pair
  matters: the stack depth from `budget` is the sufficient bound,
  and running with a smaller `maxStack` may trap (R18-2).

Honest limits: first-order fragment only (`lam`/`app`/`repeat`
do not compile); the VM-to-source direction (a select-VM
continuation implying a source budget) is not proved here — it
needs a select-VM analogue of `evalSteps_exact`, which is stated
for the jump VM's `bcompile`; stack-depth minimality is not
claimed (`budget_correct` already states sufficiency only);
magnitude/memory/wall-clock are not covered.  Numbers for both
R18 examples are pinned by `tests/SelectSteps.lean`.
-/

namespace AxiomVM
open AxiomLang

/-- Compiled code length is at most the erased program's node
count: every constructor contributes at most one instruction
beyond its children (`ite` and binary operators add exactly one). -/
theorem compile_length_le_erase_size {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) {code : List Instr}
    (h : compile e = some code) :
    code.length ≤ e.erase.size := by
  induction e generalizing code with
  | litNat n =>
      simp only [compile] at h
      injection h with h; subst h
      simp [Expr.erase, Raw.size]
  | litInt n =>
      simp only [compile] at h
      injection h with h; subst h
      simp [Expr.erase, Raw.size]
  | litBool b =>
      simp only [compile] at h
      injection h with h; subst h
      simp [Expr.erase, Raw.size]
  | var x =>
      simp only [compile] at h
      split at h
      · injection h with h; subst h
        simp [Expr.erase, Raw.size]
      · simp at h
  | lam body ih =>
      simp [compile] at h
  | app f a ihf iha =>
      simp [compile] at h
  | ite c t e ihc iht ihe =>
      simp only [compile] at h
      cases hc : compile c with
      | none => simp [hc] at h
      | some cc =>
      cases ht : compile t with
      | none => simp [hc, ht] at h
      | some ct =>
      cases he : compile e with
      | none => simp [hc, ht, he] at h
      | some ce =>
          simp only [hc, ht, he, Option.some.injEq] at h
          subst h
          have hc' := ihc hc
          have ht' := iht ht
          have he' := ihe he
          simp only [Expr.erase, Raw.size, List.length_append,
            List.length_singleton]
          omega
  | add a b iha ihb =>
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at h
      | some cb =>
          simp only [ha, hb, Option.some.injEq] at h
          subst h
          have ha' := iha ha
          have hb' := ihb hb
          simp only [Expr.erase, Raw.size, List.length_append,
            List.length_singleton]
          omega
  | sub a b iha ihb =>
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at h
      | some cb =>
          simp only [ha, hb, Option.some.injEq] at h
          subst h
          have ha' := iha ha
          have hb' := ihb hb
          simp only [Expr.erase, Raw.size, List.length_append,
            List.length_singleton]
          omega
  | mul a b iha ihb =>
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at h
      | some cb =>
          simp only [ha, hb, Option.some.injEq] at h
          subst h
          have ha' := iha ha
          have hb' := ihb hb
          simp only [Expr.erase, Raw.size, List.length_append,
            List.length_singleton]
          omega
  | lt a b iha ihb =>
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at h
      | some cb =>
          simp only [ha, hb, Option.some.injEq] at h
          subst h
          have ha' := iha ha
          have hb' := ihb hb
          simp only [Expr.erase, Raw.size, List.length_append,
            List.length_singleton]
          omega
  | eqNat a b iha ihb =>
      simp only [compile] at h
      cases ha : compile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at h
      | some cb =>
          simp only [ha, hb, Option.some.injEq] at h
          subst h
          have ha' := iha ha
          have hb' := ihb hb
          simp only [Expr.erase, Raw.size, List.length_append,
            List.length_singleton]
          omega
  | «repeat» count stepE init ihc ihs ihi =>
      simp [compile] at h

/-- Compiled code length is at most the erased program's weight. -/
theorem compile_length_le_erase_weight {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) {code : List Instr}
    (h : compile e = some code) :
    code.length ≤ e.erase.weight :=
  Nat.le_trans (compile_length_le_erase_size e h)
    (Raw.size_le_weight _)

/-- A program accepted by the weighted gate that compiles runs on
the select VM with the budget pair from `budget`, and the fuel
part of that pair is at most the gate-fixed `maxWeight`: the gate
weight — not the `evalSteps` total-step budget — bounds select-VM
fuel.  The stack depth from `budget` is the sufficient bound; a
smaller `maxStack` may trap (R18-2). -/
theorem weighted_gate_to_select_vm {maxWeight : Nat} {τ : Ty}
    {r : Raw} {e : Expr [] τ} {fuel d : Nat}
    (hgate : checkClosedWeighted maxWeight τ r = some e)
    (hbudget : budget e = some (fuel, d)) :
    fuel ≤ maxWeight ∧ ∃ code val,
      compile e = some code ∧ valueOf τ (e.eval .nil) = some val ∧
        exec d [] fuel code [] = .cont [val] 0 := by
  obtain ⟨-, hw, herase, -, -⟩ := checkClosedWeighted_some hgate
  have hcomp : ∃ code, compile e = some code := by
    cases hc : compile e with
    | none => simp [budget, hc] at hbudget
    | some code => exact ⟨code, rfl⟩
  obtain ⟨code, hc⟩ := hcomp
  have hlen : code.length ≤ maxWeight := by
    have h1 := compile_length_le_erase_weight e hc
    rw [herase] at h1
    exact Nat.le_trans h1 hw
  have hfuel : fuel = code.length := by
    cases hd : stackDepth e with
    | none => simp [budget, hc, hd] at hbudget
    | some d' =>
        simp only [budget, hc, hd] at hbudget
        obtain ⟨hfuel, -⟩ := Prod.mk.inj (Option.some.inj hbudget)
        exact hfuel.symm
  obtain ⟨val, hval⟩ :=
    valueOf_some_of_firstOrder (compile_firstOrder hc) (e.eval .nil)
  obtain ⟨code', hcomp', hexec⟩ :=
    budget_correct e .nil rfl hbudget hval
  have hcc : code = code' := Option.some.inj (hc.symm.trans hcomp')
  subst hcc
  refine ⟨?_, code, val, hc, hval, hexec⟩
  omega

#print axioms AxiomVM.compile_length_le_erase_size
#print axioms AxiomVM.compile_length_le_erase_weight
#print axioms AxiomVM.weighted_gate_to_select_vm

end AxiomVM
