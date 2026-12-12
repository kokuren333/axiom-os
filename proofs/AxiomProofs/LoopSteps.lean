import AxiomProofs.Steps
import AxiomProofs.Bounded
import AxiomVM.Loop

/-!
# Charge table for loops: source total-step budget ↔ loop-VM fuel

Lane 5.  `AxiomProofs.BranchSteps` relates `evalSteps` to the jump VM
for the loop-free fragment with ratio `3/2`.  With `repeat` the ratio
`3/2` fails (thread 11 seq 36: `repeat 7 (fun x => x) 0` needs 18
source steps and 31 VM fuel, `⌊3·18/2⌋ = 27`).  This file proves the
affine bound with coefficient `2`:

* `lcost_le_steps`: for *every* expression (no compile hypothesis
  needed), if `evalSteps b e venv` succeeds with remaining `r`, then
  `lcost e env + 1 ≤ 2 * (b - r)`: twice the consumed source steps
  cover the exact loop-VM fuel.
* `source_budget_to_loop_vm`: if the source succeeds under budget
  `b`, the `lcompile`d code succeeds under loop-VM fuel `2 * b` and
  pushes the same value, with exactly `2 * b - lcost e env` left.
* `bounded_to_loop_vm`: the same from a magnitude-capped
  `evalBounded cap b` success (one direction only).

The coefficient `2` cannot be lowered to any `c < 2` uniformly: the
identity loop `repeat n (fun x => x) 0` has `lcost = 4n + 3` and
source cost `2n + 4` (tests/LoopSteps.lean).
-/

namespace AxiomVM
open AxiomLang

/-- Loop half: `k` iterations consuming `b - r` source steps cost at
most `2 * (b - r) + 1` loop-VM fuel, given the bound for the body at
every related environment. -/
theorem loopCost_le_steps {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    (H : ∀ {venv' : VEnv (τ :: Γ)} {envD' : Env (τ :: Γ)},
      VEnv.Rel venv' envD' →
      ∀ (b : Nat) (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ b}),
        evalSteps b body venv' = some (v, r) →
        lcost body envD' + 1 ≤ 2 * (b - r.val)) :
    ∀ (k b : Nat) (vi : AxiomLang.Value τ) (a : τ.denote)
      (w : AxiomLang.Value τ) (r : {r : Nat // r ≤ b}),
      Value.Rel τ vi a →
      loopSteps body venv k b vi = some (w, r) →
      loopCost (fun x => lcost body (.cons x envD))
          (fun x => body.eval (.cons x envD)) k a ≤ 2 * (b - r.val) + 1 := by
  intro k
  induction k with
  | zero =>
      intro b vi a w r _ h
      simp only [loopSteps, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [loopCost]
  | succ k ih =>
      intro b vi a w r hrel h
      cases b with
      | zero => simp [loopSteps] at h
      | succ n =>
          simp only [loopSteps, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨⟨v', ⟨b₁, hb₁⟩⟩, h₁, ⟨w', ⟨r', hr'⟩⟩, h₂, h₃⟩ := h
          simp only [Prod.mk.injEq] at h₃
          obtain ⟨rfl, rfl⟩ := h₃
          have hcons : VEnv.Rel (.cons vi venv) (.cons a envD) := .cons hrel henv
          have e₁ := H hcons n v' ⟨b₁, hb₁⟩ h₁
          have hrel' := evalSteps_sound body hcons h₁
          have e₂ := ih b₁ v' _ w' ⟨r', hr'⟩ hrel' h₂
          simp only [loopCost]
          dsimp only at e₁ e₂ hb₁ hr' ⊢
          omega

/-- Twice the consumed source steps cover the exact loop-VM fuel, for
every expression and every successful total-step run. -/
theorem lcost_le_steps : ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {venv : VEnv Γ} {envD : Env Γ}, VEnv.Rel venv envD →
    ∀ (b : Nat) (v : AxiomLang.Value τ) (r : {r : Nat // r ≤ b}),
      evalSteps b e venv = some (v, r) →
      lcost e envD + 1 ≤ 2 * (b - r.val)
  | _, _, .litNat _, _, _, _, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; simp [lcost]
  | _, _, .litInt _, _, _, _, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; simp [lcost]
  | _, _, .litBool _, _, _, _, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; simp [lcost]
  | _, _, .var _, _, _, _, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; simp [lcost]
  | _, _, .lam _, _, _, _, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; simp [lcost]
  | _, _, .app _ _, _, _, _, b, v, r, h => by
      have := r.property
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          have hr : r.val ≤ n := by
            simp only [evalSteps, Option.bind_eq_some_iff] at h
            obtain ⟨⟨_, ⟨b₁, hb₁⟩⟩, _, ⟨_, ⟨b₂, hb₂⟩⟩, _, h₃⟩ := h
            split at h₃
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h₃
            obtain ⟨⟨_, ⟨r', hr'⟩⟩, _, -, rfl⟩ := h₃
            dsimp only at hb₁ hb₂ hr' ⊢; omega
          simp [lcost]; omega
  | _, _, .ite c t e, _, envD, henv, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.bind_eq_some_iff] at h
          obtain ⟨⟨vc, ⟨b₁, hb₁⟩⟩, h₁, h₂⟩ := h
          have e₁ := lcost_le_steps c henv n vc ⟨b₁, hb₁⟩ h₁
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
              have e₂ := lcost_le_steps t henv b₁ v' ⟨r', hr'⟩ h₃
              simp only [lcost, hrel] at e₁ e₂ ⊢
              omega
          | false =>
              simp only [Option.map_eq_some_iff] at h₂
              obtain ⟨⟨v', ⟨r', hr'⟩⟩, h₃, h₄⟩ := h₂
              simp only [Prod.mk.injEq] at h₄
              obtain ⟨rfl, rfl⟩ := h₄
              have e₂ := lcost_le_steps e henv b₁ v' ⟨r', hr'⟩ h₃
              simp only [lcost, hrel] at e₁ e₂ ⊢
              omega
  | _, _, .add a c, _, _, henv, b, v, r, h
  | _, _, .sub a c, _, _, henv, b, v, r, h
  | _, _, .mul a c, _, _, henv, b, v, r, h
  | _, _, .lt a c, _, _, henv, b, v, r, h
  | _, _, .eqNat a c, _, _, henv, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.bind_eq_some_iff] at h
          obtain ⟨⟨va, ⟨b₁, hb₁⟩⟩, h₁, ⟨vb, ⟨b₂, hb₂⟩⟩, h₂, h₃⟩ := h
          have e₁ := lcost_le_steps a henv n va ⟨b₁, hb₁⟩ h₁
          have e₂ := lcost_le_steps c henv b₁ vb ⟨b₂, hb₂⟩ h₂
          dsimp only at e₁ e₂
          cases va; cases vb
          simp only [Option.some.injEq, Prod.mk.injEq] at h₃
          obtain ⟨-, rfl⟩ := h₃
          simp only [lcost]; omega
  | _, _, .repeat count (.lam body) init, venv, envD, henv, b, v, r, h => by
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          simp only [evalSteps, Option.bind_eq_some_iff] at h
          obtain ⟨⟨vc, ⟨b₁, hb₁⟩⟩, h₁, ⟨vs, ⟨b₂, hb₂⟩⟩, h₂, ⟨vi, ⟨b₃, hb₃⟩⟩, h₃, h₄⟩ := h
          cases b₁ with
          | zero => simp [evalSteps] at h₂
          | succ m =>
          simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h₂
          obtain ⟨rfl, hm⟩ := h₂
          have hm' : b₂ = m := by simpa using hm.symm
          subst hm'
          have e₁ := lcost_le_steps count henv n vc _ h₁
          have e₃ := lcost_le_steps init henv b₂ vi ⟨b₃, hb₃⟩ h₃
          have hrc := evalSteps_sound count henv h₁
          have hri := evalSteps_sound init henv h₃
          cases vc with
          | nat k =>
          simp only [Value.Rel] at hrc
          simp only [Option.map_eq_some_iff] at h₄
          obtain ⟨⟨w, ⟨r', hr'⟩⟩, h₅, h₆⟩ := h₄
          simp only [Prod.mk.injEq] at h₆
          obtain ⟨rfl, rfl⟩ := h₆
          have e₄ := loopCost_le_steps body henv
            (fun hrel b v r h => lcost_le_steps body hrel b v r h)
            k b₃ vi _ w ⟨r', hr'⟩ hri h₅
          simp only [lcost, hrc] at e₁ e₃ e₄ ⊢
          omega
  | _, _, .repeat count (.var x) init, _, _, _, b, v, r, h
  | _, _, .repeat count (.app f a) init, _, _, _, b, v, r, h
  | _, _, .repeat count (.ite c t e) init, _, _, _, b, v, r, h
  | _, _, .repeat count (.repeat c s i) init, _, _, _, b, v, r, h => by
      have := r.property
      cases b with
      | zero => simp [evalSteps] at h
      | succ n =>
          have hr : r.val ≤ n := by
            simp only [evalSteps, Option.bind_eq_some_iff] at h
            obtain ⟨⟨_, ⟨b₁, hb₁⟩⟩, _, ⟨_, ⟨b₂, hb₂⟩⟩, _, ⟨_, ⟨b₃, hb₃⟩⟩, _, h₄⟩ := h
            split at h₄
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h₄
            obtain ⟨⟨_, ⟨r', hr'⟩⟩, _, -, rfl⟩ := h₄
            dsimp only at hb₁ hb₂ hb₃ hr' ⊢; omega
          simp [lcost]; omega

/-- Source budget ⇒ loop-VM fuel.  If the source program succeeds
under total-step budget `b`, its `lcompile`d code (stack room
`ldepth`) succeeds under loop-VM fuel `2 * b`, pushes the same value,
and leaves exactly `2 * b - lcost e env`. -/
theorem source_budget_to_loop_vm {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    {vals : List Value} (hvals : envValues envD = some vals)
    {code : List LInstr} (hcomp : lcompile e (topSlots Γ.length) = some code)
    {val : Value} (hval : valueOf τ (e.eval envD) = some val)
    {b : Nat} {v : AxiomLang.Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalSteps b e venv = some (v, r))
    (maxStack : Nat) (hs : ldepth e ≤ maxStack) :
    lrun maxStack (2 * b) vals code = .cont [val] (2 * b - lcost e envD) := by
  have hle := lcost_le_steps e henv b v r h
  have := r.property
  have R := lrun_correct e envD hvals hcomp hval maxStack (2 * b - lcost e envD) hs
  rwa [show lcost e envD + (2 * b - lcost e envD) = 2 * b by omega] at R

/-- Same transfer through the magnitude-capped evaluator
(`evalBounded_to_evalSteps`), one direction only. -/
theorem bounded_to_loop_vm {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {venv : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel venv envD)
    {vals : List Value} (hvals : envValues envD = some vals)
    {code : List LInstr} (hcomp : lcompile e (topSlots Γ.length) = some code)
    {val : Value} (hval : valueOf τ (e.eval envD) = some val)
    {cap b : Nat} {v : AxiomLang.Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalBounded cap b e venv = some (v, r))
    (maxStack : Nat) (hs : ldepth e ≤ maxStack) :
    lrun maxStack (2 * b) vals code = .cont [val] (2 * b - lcost e envD) :=
  source_budget_to_loop_vm e henv hvals hcomp hval
    (evalBounded_to_evalSteps e venv h) maxStack hs

end AxiomVM
