import AxiomProofs.LoopSteps

/-!
# Loop-VM fuel ⇒ source total-step budget (lane 5)

`AxiomProofs.LoopSteps` proves the source → loop-VM direction
(`source_budget_to_loop_vm`: source budget `b` ⇒ VM fuel `2 * b`).
This file proves the converse with the same coefficient:

* `lsteps e env`: the exact number of source total-step units the
  `lcompile`d fragment consumes on the path actually taken.
* `evalSteps_lsteps`: for every `lcompile`d expression and related
  environments, `evalSteps (lsteps e env + d)` succeeds and leaves
  exactly `d`.
* `lsteps_le_lcost`: `lsteps e env ≤ 2 * lcost e env` for every
  expression.
* `loop_vm_to_source_budget`: if the compiled code continues under
  loop-VM fuel `F` (stack room `ldepth`), the source program succeeds
  under total-step budget `2 * F`.

Together with `lcost_le_steps` this pins the two cost models to each
other within a factor `2` in both directions.  The coefficient here is
not shown to be optimal: `repeat 0 (fun x => x) 0` has `lsteps = 4`
and `lcost = 3`.
-/

namespace AxiomVM
open AxiomLang

/-- Source cost of `k` iterations: one unit per iteration plus the
body's cost at each accumulator value. -/
def loopPath {α : Type} (f : α → Nat) (g : α → α) : Nat → α → Nat
  | 0, _ => 0
  | n + 1, a => 1 + f a + loopPath f g n (g a)

/-- Exact source total-step cost of the path actually taken, for the
fragment that `lcompile` accepts (`lam` counts only directly under
`repeat`). -/
def lsteps : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Env Γ → Nat
  | _, _, .litNat _, _ => 1
  | _, _, .litInt _, _ => 1
  | _, _, .litBool _, _ => 1
  | _, _, .var _, _ => 1
  | _, _, .lam _, _ => 0
  | _, _, .app _ _, _ => 0
  | _, _, .ite c t e, env =>
      match c.eval env with
      | true => lsteps c env + lsteps t env + 1
      | false => lsteps c env + lsteps e env + 1
  | _, _, .add a b, env => lsteps a env + lsteps b env + 1
  | _, _, .sub a b, env => lsteps a env + lsteps b env + 1
  | _, _, .mul a b, env => lsteps a env + lsteps b env + 1
  | _, _, .lt a b, env => lsteps a env + lsteps b env + 1
  | _, _, .eqNat a b, env => lsteps a env + lsteps b env + 1
  | _, _, .repeat count (.lam body) init, env =>
      lsteps count env + 1 + lsteps init env + 1 +
        loopPath (fun a => lsteps body (.cons a env))
          (fun a => body.eval (.cons a env)) (count.eval env) (init.eval env)
  | _, _, .repeat _ _ _, _ => 0

/-! ### Cost comparison -/

theorem loopPath_le_loopCost {α : Type} (F L : α → Nat) (g : α → α)
    (h : ∀ a, F a ≤ 2 * L a) :
    ∀ (k : Nat) (a : α), loopPath F g k a + 2 ≤ 2 * loopCost L g k a
  | 0, a => by simp [loopPath, loopCost]
  | k + 1, a => by
      have := loopPath_le_loopCost F L g h k (g a)
      have := h a
      simp only [loopPath, loopCost]; omega

theorem lsteps_le_lcost : ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : Env Γ),
    lsteps e env ≤ 2 * lcost e env
  | _, _, .litNat _, _ => by simp [lsteps, lcost]
  | _, _, .litInt _, _ => by simp [lsteps, lcost]
  | _, _, .litBool _, _ => by simp [lsteps, lcost]
  | _, _, .var _, _ => by simp [lsteps, lcost]
  | _, _, .lam _, _ => by simp [lsteps, lcost]
  | _, _, .app _ _, _ => by simp [lsteps, lcost]
  | _, _, .ite c t e, env => by
      have hc := lsteps_le_lcost c env
      have ht := lsteps_le_lcost t env
      have he := lsteps_le_lcost e env
      cases hb : c.eval env <;> simp only [lsteps, lcost, hb] <;> omega
  | _, _, .add a b, env => by
      have := lsteps_le_lcost a env; have := lsteps_le_lcost b env
      simp only [lsteps, lcost]; omega
  | _, _, .sub a b, env => by
      have := lsteps_le_lcost a env; have := lsteps_le_lcost b env
      simp only [lsteps, lcost]; omega
  | _, _, .mul a b, env => by
      have := lsteps_le_lcost a env; have := lsteps_le_lcost b env
      simp only [lsteps, lcost]; omega
  | _, _, .lt a b, env => by
      have := lsteps_le_lcost a env; have := lsteps_le_lcost b env
      simp only [lsteps, lcost]; omega
  | _, _, .eqNat a b, env => by
      have := lsteps_le_lcost a env; have := lsteps_le_lcost b env
      simp only [lsteps, lcost]; omega
  | _, _, .repeat count (.lam body) init, env => by
      have h1 := lsteps_le_lcost count env
      have h2 := lsteps_le_lcost init env
      have h3 := loopPath_le_loopCost (fun a => lsteps body (.cons a env))
        (fun a => lcost body (.cons a env)) (fun a => body.eval (.cons a env))
        (fun a => lsteps_le_lcost body (.cons a env)) (count.eval env) (init.eval env)
      simp only [lsteps, lcost]; omega
  | _, _, .repeat _ (.var _) _, _ => by simp [lsteps, lcost]
  | _, _, .repeat _ (.app _ _) _, _ => by simp [lsteps, lcost]
  | _, _, .repeat _ (.ite _ _ _) _, _ => by simp [lsteps, lcost]
  | _, _, .repeat _ (.repeat _ _ _) _, _ => by simp [lsteps, lcost]

/-! ### The source run consumes exactly `lsteps` -/

/-- Loop half of `evalSteps_lsteps`. -/
theorem loopSteps_loopPath {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    (H : ∀ {venv' : VEnv (τ :: Γ)} {envD' : Env (τ :: Γ)},
      VEnv.Rel venv' envD' → ∀ d : Nat,
        ∃ (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ lsteps body envD' + d}),
          evalSteps (lsteps body envD' + d) body venv' = some (v, r) ∧ r.val = d) :
    ∀ (k : Nat) (vi : AxiomLang.Value τ) (a : τ.denote), Value.Rel τ vi a →
      ∀ d : Nat,
        ∃ (w : AxiomLang.Value τ)
          (r : {r : Nat // r ≤ loopPath (fun x => lsteps body (.cons x envD))
                (fun x => body.eval (.cons x envD)) k a + d}),
          loopSteps body venv k
            (loopPath (fun x => lsteps body (.cons x envD))
              (fun x => body.eval (.cons x envD)) k a + d) vi = some (w, r) ∧
          r.val = d := by
  intro k
  induction k with
  | zero =>
      intro vi a _ d
      refine ⟨vi, ⟨d, by simp [loopPath]⟩, ?_, rfl⟩
      simp only [loopPath, Nat.zero_add, loopSteps]
  | succ k ih =>
      intro vi a hrel d
      have hcons : VEnv.Rel (.cons vi venv) (.cons a envD) := .cons hrel henv
      obtain ⟨v', ⟨r₁, hr₁⟩, h₁, hr₁eq⟩ := H hcons
        (loopPath (fun x => lsteps body (.cons x envD))
          (fun x => body.eval (.cons x envD)) k (body.eval (.cons a envD)) + d)
      dsimp only at hr₁eq
      subst hr₁eq
      have hrel' := evalSteps_sound body hcons h₁
      obtain ⟨w, ⟨r₂, hr₂⟩, h₂, hr₂eq⟩ := ih v' _ hrel' d
      dsimp only at hr₂eq
      subst hr₂eq
      have hB : loopPath (fun x => lsteps body (.cons x envD))
            (fun x => body.eval (.cons x envD)) (k + 1) a + r₂ =
          (lsteps body (.cons a envD) +
            (loopPath (fun x => lsteps body (.cons x envD))
              (fun x => body.eval (.cons x envD)) k (body.eval (.cons a envD)) + r₂)) + 1 := by
        simp only [loopPath]; omega
      rw [hB]
      simp only [loopSteps, h₁, Option.bind_some, h₂, Option.map_some]
      exact ⟨_, _, rfl, rfl⟩

/-- For every `lcompile`d expression and related environments, the
source total-step run with budget `lsteps e env + d` succeeds and
leaves exactly `d`. -/
theorem evalSteps_lsteps : ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) {ρ : List Slot}
    {code : List LInstr}, lcompile e ρ = some code →
    ∀ {venv : VEnv Γ} {envD : Env Γ}, VEnv.Rel venv envD → ∀ d : Nat,
      ∃ (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ lsteps e envD + d}),
        evalSteps (lsteps e envD + d) e venv = some (v, r) ∧ r.val = d
  | _, _, .litNat _, _, _, _, _, _, _, d => by
      rw [show lsteps _ _ + d = d + 1 by simp [lsteps]; omega]
      simp [evalSteps]
  | _, _, .litInt _, _, _, _, _, _, _, d => by
      rw [show lsteps _ _ + d = d + 1 by simp [lsteps]; omega]
      simp [evalSteps]
  | _, _, .litBool _, _, _, _, _, _, _, d => by
      rw [show lsteps _ _ + d = d + 1 by simp [lsteps]; omega]
      simp [evalSteps]
  | _, _, .var _, _, _, _, _, _, _, d => by
      rw [show lsteps _ _ + d = d + 1 by simp [lsteps]; omega]
      simp [evalSteps]
  | _, _, .lam _, _, _, h, _, _, _, _ => by simp [lcompile] at h
  | _, _, .app _ _, _, _, h, _, _, _, _ => by simp [lcompile] at h
  | _, _, .add a b, ρ, _, hcomp, venv, envD, henv, d => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      obtain ⟨vb, ⟨rb, hrb⟩, hb, hrbeq⟩ := evalSteps_lsteps b hcb henv d
      dsimp only at hrbeq; subst hrbeq
      obtain ⟨va, ⟨ra, hra⟩, ha, hraeq⟩ := evalSteps_lsteps a hca henv (lsteps b envD + rb)
      dsimp only at hraeq; subst hraeq
      have sa := evalSteps_sound a henv ha
      have sb := evalSteps_sound b henv hb
      rw [show lsteps (.add a b) envD + rb = (lsteps a envD + (lsteps b envD + rb)) + 1 by
        simp only [lsteps]; omega]
      cases va; cases vb
      simp only [evalSteps, ha, Option.bind_some, hb]
      exact ⟨_, _, rfl, rfl⟩
  | _, _, .sub a b, ρ, _, hcomp, venv, envD, henv, d => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      obtain ⟨vb, ⟨rb, hrb⟩, hb, hrbeq⟩ := evalSteps_lsteps b hcb henv d
      dsimp only at hrbeq; subst hrbeq
      obtain ⟨va, ⟨ra, hra⟩, ha, hraeq⟩ := evalSteps_lsteps a hca henv (lsteps b envD + rb)
      dsimp only at hraeq; subst hraeq
      rw [show lsteps (.sub a b) envD + rb = (lsteps a envD + (lsteps b envD + rb)) + 1 by
        simp only [lsteps]; omega]
      cases va; cases vb
      simp only [evalSteps, ha, Option.bind_some, hb]
      exact ⟨_, _, rfl, rfl⟩
  | _, _, .mul a b, ρ, _, hcomp, venv, envD, henv, d => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      obtain ⟨vb, ⟨rb, hrb⟩, hb, hrbeq⟩ := evalSteps_lsteps b hcb henv d
      dsimp only at hrbeq; subst hrbeq
      obtain ⟨va, ⟨ra, hra⟩, ha, hraeq⟩ := evalSteps_lsteps a hca henv (lsteps b envD + rb)
      dsimp only at hraeq; subst hraeq
      rw [show lsteps (.mul a b) envD + rb = (lsteps a envD + (lsteps b envD + rb)) + 1 by
        simp only [lsteps]; omega]
      cases va; cases vb
      simp only [evalSteps, ha, Option.bind_some, hb]
      exact ⟨_, _, rfl, rfl⟩
  | _, _, .lt a b, ρ, _, hcomp, venv, envD, henv, d => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      obtain ⟨vb, ⟨rb, hrb⟩, hb, hrbeq⟩ := evalSteps_lsteps b hcb henv d
      dsimp only at hrbeq; subst hrbeq
      obtain ⟨va, ⟨ra, hra⟩, ha, hraeq⟩ := evalSteps_lsteps a hca henv (lsteps b envD + rb)
      dsimp only at hraeq; subst hraeq
      rw [show lsteps (.lt a b) envD + rb = (lsteps a envD + (lsteps b envD + rb)) + 1 by
        simp only [lsteps]; omega]
      cases va; cases vb
      simp only [evalSteps, ha, Option.bind_some, hb]
      exact ⟨_, _, rfl, rfl⟩
  | _, _, .eqNat a b, ρ, _, hcomp, venv, envD, henv, d => by
      simp only [lcompile] at hcomp
      cases hca : lcompile a ρ with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : lcompile b (ρ.map Slot.shift) with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      obtain ⟨vb, ⟨rb, hrb⟩, hb, hrbeq⟩ := evalSteps_lsteps b hcb henv d
      dsimp only at hrbeq; subst hrbeq
      obtain ⟨va, ⟨ra, hra⟩, ha, hraeq⟩ := evalSteps_lsteps a hca henv (lsteps b envD + rb)
      dsimp only at hraeq; subst hraeq
      rw [show lsteps (.eqNat a b) envD + rb = (lsteps a envD + (lsteps b envD + rb)) + 1 by
        simp only [lsteps]; omega]
      cases va; cases vb
      simp only [evalSteps, ha, Option.bind_some, hb]
      exact ⟨_, _, rfl, rfl⟩
  | _, _, .ite c t e, ρ, _, hcomp, venv, envD, henv, d => by
      simp only [lcompile] at hcomp
      cases hcc : lcompile c ρ with
      | none => simp [hcc] at hcomp
      | some cc =>
      cases hct : lcompile t ρ with
      | none => simp [hcc, hct] at hcomp
      | some ct =>
      cases hce : lcompile e ρ with
      | none => simp [hcc, hct, hce] at hcomp
      | some ce =>
      cases hb : c.eval envD with
      | true =>
          obtain ⟨vt, ⟨rt, hrt⟩, ht, hrteq⟩ := evalSteps_lsteps t hct henv d
          dsimp only at hrteq; subst hrteq
          obtain ⟨vc, ⟨rc, hrc⟩, hc, hrceq⟩ :=
            evalSteps_lsteps c hcc henv (lsteps t envD + rt)
          dsimp only at hrceq; subst hrceq
          have sc := evalSteps_sound c henv hc
          rw [show lsteps (.ite c t e) envD + rt = (lsteps c envD + (lsteps t envD + rt)) + 1 by
            simp only [lsteps, hb]; omega]
          cases vc with
          | bool bb =>
          simp only [Value.Rel, hb] at sc
          subst sc
          simp only [evalSteps, hc, Option.bind_some, ht, Option.map_some]
          exact ⟨_, _, rfl, rfl⟩
      | false =>
          obtain ⟨ve, ⟨re, hre⟩, he, hreeq⟩ := evalSteps_lsteps e hce henv d
          dsimp only at hreeq; subst hreeq
          obtain ⟨vc, ⟨rc, hrc⟩, hc, hrceq⟩ :=
            evalSteps_lsteps c hcc henv (lsteps e envD + re)
          dsimp only at hrceq; subst hrceq
          have sc := evalSteps_sound c henv hc
          rw [show lsteps (.ite c t e) envD + re = (lsteps c envD + (lsteps e envD + re)) + 1 by
            simp only [lsteps, hb]; omega]
          cases vc with
          | bool bb =>
          simp only [Value.Rel, hb] at sc
          subst sc
          simp only [evalSteps, hc, Option.bind_some, he, Option.map_some]
          exact ⟨_, _, rfl, rfl⟩
  | _, τ, .repeat count (.lam body) init, ρ, _, hcomp, venv, envD, henv, d => by
      simp only [lcompile] at hcomp
      split at hcomp
      · cases hci : lcompile init ρ with
        | none => simp [hci] at hcomp
        | some ci =>
        cases hcc : lcompile count (ρ.map Slot.shift) with
        | none => simp [hci, hcc] at hcomp
        | some cc =>
        cases hcb : lcompile body (.stk 0 :: ρ.map Slot.shift) with
        | none => simp [hci, hcc, hcb] at hcomp
        | some cb =>
        -- the loop part, with the accumulator from `init`
        obtain ⟨vi, ⟨ri, hri⟩, hi, hrieq⟩ := evalSteps_lsteps init hci henv
          (loopPath (fun x => lsteps body (.cons x envD))
            (fun x => body.eval (.cons x envD)) (count.eval envD) (init.eval envD) + d)
        dsimp only at hrieq; subst hrieq
        have si := evalSteps_sound init henv hi
        obtain ⟨w, ⟨rw', hrw⟩, hw, hrweq⟩ := loopSteps_loopPath body henv
          (fun hrel d' => evalSteps_lsteps body hcb hrel d') (count.eval envD) vi
          (init.eval envD) si d
        dsimp only at hrweq; subst hrweq
        obtain ⟨vc, ⟨rc, hrc⟩, hc, hrceq⟩ := evalSteps_lsteps count hcc henv
          ((lsteps init envD + (loopPath (fun x => lsteps body (.cons x envD))
            (fun x => body.eval (.cons x envD)) (count.eval envD) (init.eval envD) + rw')) + 1)
        dsimp only at hrceq; subst hrceq
        have sc := evalSteps_sound count henv hc
        rw [show lsteps (.repeat count (.lam body) init) envD + rw' =
            (lsteps count envD + ((lsteps init envD + (loopPath (fun x => lsteps body (.cons x envD))
              (fun x => body.eval (.cons x envD)) (count.eval envD) (init.eval envD) + rw')) + 1)) + 1 by
          simp only [lsteps]; omega]
        cases vc with
        | nat k =>
        simp only [Value.Rel] at sc
        subst sc
        simp only [evalSteps, hc, Option.bind_some, hi, hw, Option.map_some]
        exact ⟨_, _, rfl, rfl⟩
      · simp at hcomp
  | _, _, .repeat _ (.var _) _, _, _, h, _, _, _, _ => by simp [lcompile] at h
  | _, _, .repeat _ (.app _ _) _, _, _, h, _, _, _, _ => by simp [lcompile] at h
  | _, _, .repeat _ (.ite _ _ _) _, _, _, h, _, _, _, _ => by simp [lcompile] at h
  | _, _, .repeat _ (.repeat _ _ _) _, _, _, h, _, _, _, _ => by simp [lcompile] at h


/-! ### The two cost models, both directions -/

/-- `lcost` and `lsteps` bound each other within a factor `2`. -/
theorem lcost_lsteps_bounds {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {code : List LInstr} (hcomp : lcompile e (topSlots Γ.length) = some code)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD) :
    lcost e envD + 1 ≤ 2 * lsteps e envD ∧ lsteps e envD ≤ 2 * lcost e envD := by
  refine ⟨?_, lsteps_le_lcost e envD⟩
  obtain ⟨v, r, h, hr⟩ := evalSteps_lsteps e hcomp henv 0
  have := lcost_le_steps e henv _ v r h
  rw [hr] at this
  simpa using this

/-- Loop-VM fuel ⇒ source budget.  If the compiled code continues
under loop-VM fuel `F` with stack room `ldepth`, the source program
succeeds under total-step budget `2 * F`. -/
theorem loop_vm_to_source_budget {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    {vals : List Value} (hvals : envValues envD = some vals)
    {code : List LInstr} (hcomp : lcompile e (topSlots Γ.length) = some code)
    {val : Value} (hval : valueOf τ (e.eval envD) = some val)
    {maxStack F : Nat} (hs : ldepth e ≤ maxStack)
    {s' : List Value} {F' : Nat} (h : lrun maxStack F vals code = .cont s' F') :
    ∃ (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ 2 * F}),
      evalSteps (2 * F) e venv = some (v, r) := by
  have hF : lcost e envD ≤ F := by
    apply Nat.le_of_not_lt
    intro hlt
    exact lrun_fuel_minimal e envD hvals hcomp hval maxStack F hs hlt s' F' h
  have hle := lsteps_le_lcost e envD
  obtain ⟨v, r, hrun, -⟩ := evalSteps_lsteps e hcomp henv (2 * F - lsteps e envD)
  have hB : lsteps e envD + (2 * F - lsteps e envD) = 2 * F := by omega
  rw [← hB]
  exact ⟨v, r, hrun⟩

end AxiomVM
