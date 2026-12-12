import AxiomProofs.Steps
import AxiomProofs.Bounded
import AxiomVM.Branch

/-!
# Charge table: source total-step budget ↔ jump-VM instruction fuel

Lane 5.  `AxiomLang.evalSteps` charges one unit per source node
(total-step budget, lane 1); `AxiomVM.bexec` charges one unit per
executed VM instruction (lane 5 jump VM).  They are different units
and neither was connected to the other (`spec/STATUS.json`,
lane 4 research (16)/(18)).  This file connects them for the
first-order fragment that `bcompile` accepts.

* `pathNodes e env`: the number of source nodes on the path actually
  taken (the untaken branch of each `ite` contributes nothing).
* `evalSteps_exact`: a successful `evalSteps` run consumes exactly
  `pathNodes`, and every budget `≥ pathNodes` succeeds.  So for this
  fragment source acceptance is exactly `pathNodes ≤ budget`.
* `pathNodes_le_bcost` / `bcost_le_pathNodes`:
  `pathNodes ≤ bcost` and `2 * bcost + 1 ≤ 3 * pathNodes`.
  Both are tight (tests/BranchSteps.lean): straight-line code has
  `bcost = pathNodes`, and a chain of taken `then` branches with
  literal conditions reaches `2 * bcost + 1 = 3 * pathNodes`.
* `source_budget_to_jump_vm`: if the source run succeeds under total
  budget `b`, the compiled jump-VM code succeeds with fuel `3 * b / 2`
  and pushes the same value.
* `jump_vm_to_source_budget`: if the compiled code continues under
  VM fuel `F`, the source run succeeds under total budget `F`.

Honest limits: first-order fragment only (`lam`/`app`/`repeat` do
not compile); the select VM (`AxiomVM.compile`) charges both branches
and is *not* covered; magnitude/memory/wall-clock are not covered.
-/

namespace AxiomVM
open AxiomLang

/-- Source nodes on the taken path. -/
def pathNodes : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Env Γ → Nat
  | _, _, .litNat _, _ => 1
  | _, _, .litInt _, _ => 1
  | _, _, .litBool _, _ => 1
  | _, _, .var _, _ => 1
  | _, _, .lam _, _ => 0
  | _, _, .app _ _, _ => 0
  | _, _, .ite c t e, env =>
      match c.eval env with
      | true => pathNodes c env + pathNodes t env + 1
      | false => pathNodes c env + pathNodes e env + 1
  | _, _, .add a b, env => pathNodes a env + pathNodes b env + 1
  | _, _, .sub a b, env => pathNodes a env + pathNodes b env + 1
  | _, _, .mul a b, env => pathNodes a env + pathNodes b env + 1
  | _, _, .lt a b, env => pathNodes a env + pathNodes b env + 1
  | _, _, .eqNat a b, env => pathNodes a env + pathNodes b env + 1
  | _, _, .repeat _ _ _, _ => 0

/-- Both cost bounds at once, by induction on the expression. -/
theorem cost_bounds {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : Env Γ) :
    ∀ {code : List BInstr}, bcompile e = some code →
      pathNodes e env ≤ bcost e env ∧
        2 * bcost e env + 1 ≤ 3 * pathNodes e env := by
  induction e with
  | litNat => intro _ _; simp [pathNodes, bcost]
  | litInt => intro _ _; simp [pathNodes, bcost]
  | litBool => intro _ _; simp [pathNodes, bcost]
  | var => intro _ _; simp [pathNodes, bcost]
  | lam => intro _ h; simp [bcompile] at h
  | app => intro _ h; simp [bcompile] at h
  | ite c t e ihc iht ihe =>
      intro code hcomp
      simp only [bcompile] at hcomp
      cases hcc : bcompile c with
      | none => simp [hcc] at hcomp
      | some cc =>
      cases hct : bcompile t with
      | none => simp [hcc, hct] at hcomp
      | some ct =>
      cases hce : bcompile e with
      | none => simp [hcc, hct, hce] at hcomp
      | some ce =>
      have Hc := ihc env hcc
      cases hb : c.eval env with
      | true =>
          have Ht := iht env hct
          simp only [pathNodes, bcost, hb]; omega
      | false =>
          have He := ihe env hce
          simp only [pathNodes, bcost, hb]; omega
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | lt a b iha ihb | eqNat a b iha ihb =>
      intro code hcomp
      simp only [bcompile] at hcomp
      cases hca : bcompile a with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : bcompile b with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      have Ha := iha env hca
      have Hb := ihb env hcb
      simp only [pathNodes, bcost]; omega
  | «repeat» => intro _ h; simp [bcompile] at h

theorem pathNodes_le_bcost {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {code : List BInstr} (h : bcompile e = some code) :
    pathNodes e env ≤ bcost e env := (cost_bounds e env h).1

theorem bcost_le_pathNodes {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {code : List BInstr} (h : bcompile e = some code) :
    2 * bcost e env + 1 ≤ 3 * pathNodes e env := (cost_bounds e env h).2


/-- Source side: for the compiled fragment, a successful total-step
run consumes exactly `pathNodes`, and every budget `≥ pathNodes`
succeeds. -/
theorem evalSteps_exact {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {code : List BInstr}, bcompile e = some code →
    ∀ {venv : VEnv Γ} {envD : Env Γ}, VEnv.Rel venv envD →
      (∀ (b : Nat) (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ b}),
          evalSteps b e venv = some (v, r) → r.val + pathNodes e envD = b) ∧
      (∀ b : Nat, pathNodes e envD ≤ b →
          ∃ (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ b}),
            evalSteps b e venv = some (v, r)) := by
  induction e with
  | litNat k =>
      intro _ _ venv envD _
      refine ⟨?_, ?_⟩
      · intro b v r h
        cases b with
        | zero => simp [evalSteps] at h
        | succ n =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; simp [pathNodes]
      · intro b hb
        cases b with
        | zero => simp [pathNodes] at hb
        | succ n => exact ⟨_, _, by simp only [evalSteps]; rfl⟩
  | litInt k =>
      intro _ _ venv envD _
      refine ⟨?_, ?_⟩
      · intro b v r h
        cases b with
        | zero => simp [evalSteps] at h
        | succ n =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; simp [pathNodes]
      · intro b hb
        cases b with
        | zero => simp [pathNodes] at hb
        | succ n => exact ⟨_, _, by simp only [evalSteps]; rfl⟩
  | litBool k =>
      intro _ _ venv envD _
      refine ⟨?_, ?_⟩
      · intro b v r h
        cases b with
        | zero => simp [evalSteps] at h
        | succ n =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; simp [pathNodes]
      · intro b hb
        cases b with
        | zero => simp [pathNodes] at hb
        | succ n => exact ⟨_, _, by simp only [evalSteps]; rfl⟩
  | var x =>
      intro _ _ venv envD _
      refine ⟨?_, ?_⟩
      · intro b v r h
        cases b with
        | zero => simp [evalSteps] at h
        | succ n =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; simp [pathNodes]
      · intro b hb
        cases b with
        | zero => simp [pathNodes] at hb
        | succ n => exact ⟨_, _, by simp only [evalSteps]; rfl⟩
  | lam => intro _ h; simp [bcompile] at h
  | app => intro _ h; simp [bcompile] at h
  | «repeat» => intro _ h; simp [bcompile] at h
  | ite c t e ihc iht ihe =>
      intro code hcomp venv envD henv
      simp only [bcompile] at hcomp
      cases hcc : bcompile c with
      | none => simp [hcc] at hcomp
      | some cc =>
      cases hct : bcompile t with
      | none => simp [hcc, hct] at hcomp
      | some ct =>
      cases hce : bcompile e with
      | none => simp [hcc, hct, hce] at hcomp
      | some ce =>
      obtain ⟨Ec, Cc⟩ := ihc hcc henv
      obtain ⟨Et, Ct⟩ := iht hct henv
      obtain ⟨Ee, Ce⟩ := ihe hce henv
      refine ⟨?_, ?_⟩
      · intro b v r h
        cases b with
        | zero => simp [evalSteps] at h
        | succ n =>
            simp only [evalSteps, Option.bind_eq_some_iff] at h
            obtain ⟨⟨vc, ⟨b₁, hb₁⟩⟩, h₁, h₂⟩ := h
            have e₁ := Ec n vc ⟨b₁, hb₁⟩ h₁
            have hrel := evalSteps_sound c henv h₁
            cases vc with
            | bool bb =>
            simp only [Value.Rel] at hrel
            cases bb with
            | true =>
                simp only [Option.map_eq_some_iff] at h₂
                obtain ⟨⟨v', ⟨r', hr'⟩⟩, h₃, h₄⟩ := h₂
                simp only [Prod.mk.injEq] at h₄
                obtain ⟨rfl, rfl⟩ := h₄
                have e₂ := Et b₁ v' ⟨r', hr'⟩ h₃
                simp only [pathNodes, hrel] at e₁ e₂ ⊢
                omega
            | false =>
                simp only [Option.map_eq_some_iff] at h₂
                obtain ⟨⟨v', ⟨r', hr'⟩⟩, h₃, h₄⟩ := h₂
                simp only [Prod.mk.injEq] at h₄
                obtain ⟨rfl, rfl⟩ := h₄
                have e₂ := Ee b₁ v' ⟨r', hr'⟩ h₃
                simp only [pathNodes, hrel] at e₁ e₂ ⊢
                omega
      · intro b hb
        cases b with
        | zero =>
            exfalso
            cases hbv : c.eval envD <;> simp [pathNodes, hbv] at hb
        | succ n =>
            have hcn : pathNodes c envD ≤ n := by
              cases hbv : c.eval envD <;> simp [pathNodes, hbv] at hb <;> omega
            obtain ⟨vc, ⟨b₁, hb₁⟩, h₁⟩ := Cc n hcn
            have e₁ := Ec n vc ⟨b₁, hb₁⟩ h₁
            have hrel := evalSteps_sound c henv h₁
            cases vc with
            | bool bb =>
            simp only [Value.Rel] at hrel
            cases bb with
            | true =>
                simp only [pathNodes, hrel] at hb e₁
                obtain ⟨v', r', h₃⟩ := Ct b₁ (by omega)
                refine ⟨v', ⟨r'.val, by have := r'.property; omega⟩, ?_⟩
                simp only [evalSteps, Option.bind_eq_some_iff]
                exact ⟨_, h₁, by simp [h₃]⟩
            | false =>
                simp only [pathNodes, hrel] at hb e₁
                obtain ⟨v', r', h₃⟩ := Ce b₁ (by omega)
                refine ⟨v', ⟨r'.val, by have := r'.property; omega⟩, ?_⟩
                simp only [evalSteps, Option.bind_eq_some_iff]
                exact ⟨_, h₁, by simp [h₃]⟩
  | add a c iha ihc | sub a c iha ihc | mul a c iha ihc
  | lt a c iha ihc | eqNat a c iha ihc =>
      intro code hcomp venv envD henv
      simp only [bcompile] at hcomp
      cases hca : bcompile a with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : bcompile c with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      obtain ⟨Ea, Ca⟩ := iha hca henv
      obtain ⟨Ec, Cc⟩ := ihc hcb henv
      refine ⟨?_, ?_⟩
      · intro b v r h
        cases b with
        | zero => simp [evalSteps] at h
        | succ n =>
            simp only [evalSteps, Option.bind_eq_some_iff] at h
            obtain ⟨⟨va, ⟨b₁, hb₁⟩⟩, h₁, ⟨vb, ⟨b₂, hb₂⟩⟩, h₂, h₃⟩ := h
            have e₁ := Ea n va ⟨b₁, hb₁⟩ h₁
            have e₂ := Ec b₁ vb ⟨b₂, hb₂⟩ h₂
            dsimp only at e₁ e₂
            cases va; cases vb
            simp only [Option.some.injEq, Prod.mk.injEq] at h₃
            obtain ⟨-, rfl⟩ := h₃
            simp only [pathNodes]; omega
      · intro b hb
        cases b with
        | zero => simp [pathNodes] at hb
        | succ n =>
            simp only [pathNodes] at hb
            obtain ⟨va, ⟨b₁, hb₁⟩, h₁⟩ := Ca n (by omega)
            have e₁ := Ea n va ⟨b₁, hb₁⟩ h₁
            dsimp only at e₁
            obtain ⟨vb, ⟨b₂, hb₂⟩, h₂⟩ := Cc b₁ (by omega)
            simp only [evalSteps, Option.bind_eq_some_iff]
            cases va; cases vb
            exact ⟨_, _, ⟨_, h₁, ⟨_, h₂, rfl⟩⟩⟩

/-- Source budget ⇒ VM fuel.  If the source program succeeds under
total-step budget `b`, its jump-VM code (stack room `bdepth`)
succeeds with fuel `3 * b / 2`, pushes the encoding of the same
denotational value, and has exactly `3 * b / 2 - bcost` fuel left. -/
theorem source_budget_to_jump_vm {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {code : List BInstr} (hcomp : bcompile e = some code)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    {vals : List Value} (hvals : envValues envD = some vals)
    {val : Value} (hval : valueOf τ (e.eval envD) = some val)
    {b : Nat} {v : AxiomLang.Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalSteps b e venv = some (v, r))
    (maxStack : Nat) (hs : bdepth e ≤ maxStack) :
    brun maxStack (3 * b / 2) vals code =
      .cont [val] (3 * b / 2 - bcost e envD) := by
  have e₁ := (evalSteps_exact e hcomp henv).1 b v r h
  have hc := bcost_le_pathNodes e envD hcomp
  have := brun_correct e envD hvals hcomp hval maxStack
    (3 * b / 2 - bcost e envD) hs
  rwa [show bcost e envD + (3 * b / 2 - bcost e envD) = 3 * b / 2 by omega]
    at this

/-- VM fuel ⇒ source budget.  If the compiled jump-VM code continues
under fuel `F` (any stack bound, any initial stack), the source
program succeeds under total-step budget `F`. -/
theorem jump_vm_to_source_budget {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {code : List BInstr} (hcomp : bcompile e = some code)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    {vals : List Value} (hvals : envValues envD = some vals)
    {val : Value} (hval : valueOf τ (e.eval envD) = some val)
    {maxStack F : Nat} {s s' : List Value} {F' : Nat}
    (h : bexec maxStack vals F code s = .cont s' F') :
    ∃ (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ F}),
      evalSteps F e venv = some (v, r) := by
  have hF : bcost e envD ≤ F := by
    apply Nat.le_of_not_lt
    intro hlt
    exact bcompile_fuel_minimal e envD hvals hcomp hval maxStack F hlt s s' F' h
  exact (evalSteps_exact e hcomp henv).2 F
    (Nat.le_trans (pathNodes_le_bcost e envD hcomp) hF)

/-- Magnitude-capped source run ⇒ jump VM (thread 11 seq 32).  A
successful `evalBounded cap b` run is an `evalSteps b` run with the same
value and remaining budget (`evalBounded_to_evalSteps`), so the jump-VM
code succeeds with fuel `3 * b / 2`.  One direction only: the VM has no
magnitude cap, so a VM success does not give `evalBounded` success at
any fixed `cap` (`tests/BranchSteps.lean`). -/
theorem bounded_to_jump_vm {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {code : List BInstr} (hcomp : bcompile e = some code)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    {vals : List Value} (hvals : envValues envD = some vals)
    {val : Value} (hval : valueOf τ (e.eval envD) = some val)
    {cap b : Nat} {v : AxiomLang.Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalBounded cap b e venv = some (v, r))
    (maxStack : Nat) (hs : bdepth e ≤ maxStack) :
    brun maxStack (3 * b / 2) vals code =
      .cont [val] (3 * b / 2 - bcost e envD) :=
  source_budget_to_jump_vm e hcomp henv hvals hval
    (evalBounded_to_evalSteps e venv h) maxStack hs

end AxiomVM
