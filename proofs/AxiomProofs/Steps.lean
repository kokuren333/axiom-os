import AxiomLang.Steps
import AxiomProofs.FuelMono

/-!
# Total-step budget: soundness transfer, monotonicity, completeness

`evalSteps` threads one remaining budget through the whole
evaluation (see `AxiomLang.Steps`), so budget `b` bounds the total
number of nodes evaluated, unlike `evalFuel`'s depth/path budget
(lane 3, `spec/ANTITHESIS.md` §I).

- `evalSteps_to_evalFuel` / `loopSteps_to_loopFuel`: success under
  step budget `b` is success under fuel `b` with the same value.
  Composed with `evalFuel_sound`, a produced value is related to
  the denotational result; at base types it *is* the denotational
  result (`runClosedSteps_some`, `runClosedSteps_int_some`).
- `evalSteps_mono_offset` / `loopSteps_mono_offset`: granting `d`
  extra budget preserves the value and adds exactly `d` to the
  remaining budget.  A gate that raises the budget never revokes
  or changes a result.
- `evalFuel_to_evalSteps` / `loopFuel_to_loopSteps`: every
  successful fuel run is a successful step run at some budget
  (the sum of the sub-budgets, via offset monotonicity).  With
  `evalFuel_exists_fuel` this gives completeness:
  `evalSteps_exists_budget` and `hasType_runClosedSteps_exists`.
  Refusal is always a total-work budget statement, never a
  semantic one.

Honest limits: a step is one source node (plus one per loop
iteration), not a VM instruction, wall-clock, or memory bound;
intermediate integer magnitude is still unbounded, and connecting
this budget to the VM lane's instruction fuel is not yet done.
-/

namespace AxiomLang

/-- Soundness transfer, evaluator and loop together, for every
budget up to the induction bound (subcalls run at data-dependent
remaining budgets, so the statement is strengthened to all
`m ≤ b`). -/
private theorem evalSteps_loopSteps_to_fuel : ∀ (b : Nat),
    (∀ (m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
      (env : VEnv Γ) {v : Value τ} {r : {r : Nat // r ≤ m}},
      evalSteps m e env = some (v, r) →
      evalFuel m e env = some v) ∧
    (∀ (m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
      {v w : Value τ} {r : {r : Nat // r ≤ m}},
      loopSteps body env k m v = some (w, r) →
      loopFuel body env k m v = some w) := by
  intro b
  induction b with
  | zero =>
      constructor
      · intro m hm Γ τ e env v r h
        obtain rfl : m = 0 := by omega
        cases e <;> simp [evalSteps] at h
      · intro m hm Γ τ body env k v w r h
        obtain rfl : m = 0 := by omega
        cases k with
        | zero =>
            simp only [loopSteps, Option.some.injEq, Prod.mk.injEq]
              at h
            obtain ⟨rfl, -⟩ := h
            simp [loopFuel]
        | succ k => simp [loopSteps] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro m hm Γ τ e env v r h
        cases m with
        | zero => cases e <;> simp [evalSteps] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            cases e with
            | litNat k =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp [evalFuel]
            | litInt k =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp [evalFuel]
            | litBool k =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp [evalFuel]
            | var x =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp [evalFuel]
            | lam body =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp [evalFuel]
            | app f a =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hf, a₂, ha, hbody⟩ := h
                obtain ⟨vf, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨va, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at ha hb₂ hbody
                cases vf with
                | closure env' body =>
                    cases hb : evalSteps b₂ body (.cons va env') with
                    | none => simp [hb] at hbody
                    | some x =>
                        obtain ⟨v', ⟨r', hr'⟩⟩ := x
                        simp only [hb, Option.map_some, Option.some.injEq,
                          Prod.mk.injEq] at hbody
                        obtain ⟨rfl, -⟩ := hbody
                        simp only [evalFuel, Option.bind_eq_some_iff]
                        exact ⟨.closure env' body,
                          ihEval m hm' f env hf, va,
                          evalFuel_mono a env
                            (ihEval b₁ (by omega) a env ha) hb₁,
                          evalFuel_mono body _
                            (ihEval b₂ (by omega) body _ hb)
                            (by omega)⟩
            | ite c t e =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                cases vc with
                | bool bb =>
                    cases bb with
                    | true =>
                        cases hb : evalSteps b₁ t env with
                        | none => simp [hb] at hbranch
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hb, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq]
                              at hbranch
                            obtain ⟨rfl, -⟩ := hbranch
                            simp only [evalFuel,
                              Option.bind_eq_some_iff]
                            exact ⟨.bool true, ihEval m hm' c env hc,
                              evalFuel_mono t env
                                (ihEval b₁ (by omega) t env hb) hb₁⟩
                    | false =>
                        cases hb : evalSteps b₁ e env with
                        | none => simp [hb] at hbranch
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hb, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq]
                              at hbranch
                            obtain ⟨rfl, -⟩ := hbranch
                            simp only [evalFuel,
                              Option.bind_eq_some_iff]
                            exact ⟨.bool false, ihEval m hm' c env hc,
                              evalFuel_mono e env
                                (ihEval b₁ (by omega) e env hb) hb₁⟩
            | add a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨⟨va, ⟨b₁, hb₁⟩⟩, ha, ⟨vb, ⟨b₂, hb₂⟩⟩, hb,
                  hres⟩ := h
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq]
                          at hres
                        obtain ⟨rfl, -⟩ := hres
                        simp only [evalFuel, Option.bind_eq_some_iff]
                        exact ⟨.int x, ihEval m hm' a env ha, .int y,
                          evalFuel_mono b env
                            (ihEval b₁ (by omega) b env hb) hb₁,
                          rfl⟩
            | sub a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨⟨va, ⟨b₁, hb₁⟩⟩, ha, ⟨vb, ⟨b₂, hb₂⟩⟩, hb,
                  hres⟩ := h
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq]
                          at hres
                        obtain ⟨rfl, -⟩ := hres
                        simp only [evalFuel, Option.bind_eq_some_iff]
                        exact ⟨.int x, ihEval m hm' a env ha, .int y,
                          evalFuel_mono b env
                            (ihEval b₁ (by omega) b env hb) hb₁,
                          rfl⟩
            | mul a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨⟨va, ⟨b₁, hb₁⟩⟩, ha, ⟨vb, ⟨b₂, hb₂⟩⟩, hb,
                  hres⟩ := h
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq]
                          at hres
                        obtain ⟨rfl, -⟩ := hres
                        simp only [evalFuel, Option.bind_eq_some_iff]
                        exact ⟨.int x, ihEval m hm' a env ha, .int y,
                          evalFuel_mono b env
                            (ihEval b₁ (by omega) b env hb) hb₁,
                          rfl⟩
            | lt a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨⟨va, ⟨b₁, hb₁⟩⟩, ha, ⟨vb, ⟨b₂, hb₂⟩⟩, hb,
                  hres⟩ := h
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq]
                          at hres
                        obtain ⟨rfl, -⟩ := hres
                        simp only [evalFuel, Option.bind_eq_some_iff]
                        exact ⟨.int x, ihEval m hm' a env ha, .int y,
                          evalFuel_mono b env
                            (ihEval b₁ (by omega) b env hb) hb₁,
                          rfl⟩
            | eqNat a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨⟨va, ⟨b₁, hb₁⟩⟩, ha, ⟨vb, ⟨b₂, hb₂⟩⟩, hb,
                  hres⟩ := h
                cases va with
                | nat x =>
                    cases vb with
                    | nat y =>
                        simp only [Option.some.injEq, Prod.mk.injEq]
                          at hres
                        obtain ⟨rfl, -⟩ := hres
                        simp only [evalFuel, Option.bind_eq_some_iff]
                        exact ⟨.nat x, ihEval m hm' a env ha, .nat y,
                          evalFuel_mono b env
                            (ihEval b₁ (by omega) b env hb) hb₁,
                          rfl⟩
            | «repeat» count step init =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, a₂, hs, a₃, hi, hloop⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vs, ⟨b₂, hb₂⟩⟩ := a₂
                obtain ⟨vi, ⟨b₃, hb₃⟩⟩ := a₃
                dsimp only at hs hi hloop hb₂ hb₃
                cases vc with
                | nat k =>
                    cases vs with
                    | closure env' body =>
                        cases hl : loopSteps body env' k b₃ vi with
                        | none => simp [hl] at hloop
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hl, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq]
                              at hloop
                            obtain ⟨rfl, -⟩ := hloop
                            simp only [evalFuel,
                              Option.bind_eq_some_iff]
                            exact ⟨.nat k, ihEval m hm' count env hc,
                              .closure env' body,
                              evalFuel_mono step env
                                (ihEval b₁ (by omega) step env hs) hb₁,
                              vi,
                              evalFuel_mono init env
                                (ihEval b₂ (by omega) init env hi)
                                (by omega),
                              loopFuel_mono body env' k
                                (ihLoop b₃ (by omega) body env' k hl)
                                (by omega)⟩
      · intro m hm Γ τ body env k v w r h
        cases m with
        | zero =>
            cases k with
            | zero =>
                simp only [loopSteps, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp [loopFuel]
            | succ k => simp [loopSteps] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            cases k with
            | zero =>
                simp only [loopSteps, Option.some.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp [loopFuel]
            | succ k =>
                simp only [loopSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hbody, hrest⟩ := h
                obtain ⟨v', ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hrest
                cases hl : loopSteps body env k b₁ v' with
                | none => simp [hl] at hrest
                | some x =>
                    obtain ⟨w', ⟨r', hr'⟩⟩ := x
                    simp only [hl, Option.map_some, Option.some.injEq,
                      Prod.mk.injEq] at hrest
                    obtain ⟨rfl, -⟩ := hrest
                    simp only [loopFuel, Option.bind_eq_some_iff]
                    exact ⟨v', ihEval m hm' body _ hbody,
                      loopFuel_mono body env k
                        (ihLoop b₁ (by omega) body env k hl) hb₁⟩

/-- Soundness transfer: a successful total-step run at budget `b`
is a successful fuel run at fuel `b` with the same value.  The
step budget is the stricter resource bound; it never changes the
answer. -/
theorem evalSteps_to_evalFuel {Γ : List Ty} {τ : Ty} {b : Nat}
    (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
    {r : {r : Nat // r ≤ b}}
    (h : evalSteps b e env = some (v, r)) :
    evalFuel b e env = some v :=
  (evalSteps_loopSteps_to_fuel b).1 b (Nat.le_refl b) e env h

/-- Soundness transfer, loop half. -/
theorem loopSteps_to_loopFuel {Γ : List Ty} {τ : Ty} {b : Nat}
    (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} {r : {r : Nat // r ≤ b}}
    (h : loopSteps body env k b v = some (w, r)) :
    loopFuel body env k b v = some w :=
  (evalSteps_loopSteps_to_fuel b).2 b (Nat.le_refl b) body env k h

/-- Total-step soundness: a produced value is related to the
denotational result (via `evalSteps_to_evalFuel` and
`evalFuel_sound`). -/
theorem evalSteps_sound {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {env : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel env envD)
    {b : Nat} {v : Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalSteps b e env = some (v, r)) :
    Value.Rel τ v (e.eval envD) :=
  evalFuel_sound e henv (evalSteps_to_evalFuel e env h)


/-- Budget monotonicity with exact remaining-budget offset,
evaluator and loop together (strengthened to all `m ≤ b` as in
the soundness transfer). -/
private theorem evalSteps_loopSteps_mono_offset : ∀ (b : Nat),
    (∀ (m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
      (env : VEnv Γ) {v : Value τ} {r : Nat} {hr : r ≤ m},
      evalSteps m e env = some (v, ⟨r, hr⟩) → ∀ (d : Nat),
      evalSteps (d + m) e env = some (v, ⟨d + r, by omega⟩)) ∧
    (∀ (m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
      {v w : Value τ} {r : Nat} {hr : r ≤ m},
      loopSteps body env k m v = some (w, ⟨r, hr⟩) → ∀ (d : Nat),
      loopSteps body env k (d + m) v = some (w, ⟨d + r, by omega⟩)) := by
  intro b
  induction b with
  | zero =>
      constructor
      · intro m hm Γ τ e env v r hr h d
        obtain rfl : m = 0 := by omega
        cases e <;> simp [evalSteps] at h
      · intro m hm Γ τ body env k v w r hr h d
        obtain rfl : m = 0 := by omega
        cases k with
        | zero =>
            simp only [loopSteps, Option.some.injEq, Prod.mk.injEq,
              Subtype.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [loopSteps]
        | succ k => simp [loopSteps] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro m hm Γ τ e env v r hr h d
        cases m with
        | zero => cases e <;> simp [evalSteps] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            show evalSteps ((d + m) + 1) e env =
              some (v, ⟨d + r, by omega⟩)
            cases e with
            | litNat k =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [evalSteps]
            | litInt k =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [evalSteps]
            | litBool k =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [evalSteps]
            | var x =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [evalSteps]
            | lam body =>
                simp only [evalSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [evalSteps]
            | app f a =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hf, a₂, ha, hbody⟩ := h
                obtain ⟨vf, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨va, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at ha hb₂ hbody
                cases vf with
                | closure env' body =>
                    cases hb : evalSteps b₂ body (.cons va env') with
                    | none => simp [hb] at hbody
                    | some x =>
                        obtain ⟨v', ⟨r', hr'⟩⟩ := x
                        simp only [hb, Option.map_some,
                          Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hbody
                        obtain ⟨rfl, rfl⟩ := hbody
                        simp only [evalSteps, Option.bind_eq_some_iff]
                        refine ⟨(.closure env' body, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval m hm' f env hf d,
                          (va, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval b₁ (by omega) a env ha d, ?_⟩
                        simp only [ihEval b₂ (by omega) body _ hb d,
                          Option.map_some]
            | ite c t e =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                cases vc with
                | bool bb =>
                    cases bb with
                    | true =>
                        cases hb : evalSteps b₁ t env with
                        | none => simp [hb] at hbranch
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hb, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq,
                              Subtype.mk.injEq] at hbranch
                            obtain ⟨rfl, rfl⟩ := hbranch
                            simp only [evalSteps,
                              Option.bind_eq_some_iff]
                            refine ⟨(.bool true, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                              ihEval m hm' c env hc d, ?_⟩
                            rw [ihEval b₁ (by omega) t env hb d]
                            simp
                    | false =>
                        cases hb : evalSteps b₁ e env with
                        | none => simp [hb] at hbranch
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hb, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq,
                              Subtype.mk.injEq] at hbranch
                            obtain ⟨rfl, rfl⟩ := hbranch
                            simp only [evalSteps,
                              Option.bind_eq_some_iff]
                            refine ⟨(.bool false, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                              ihEval m hm' c env hc d, ?_⟩
                            rw [ihEval b₁ (by omega) e env hb d]
                            simp
            | add a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hres
                        obtain ⟨rfl, rfl⟩ := hres
                        simp only [evalSteps, Option.bind_eq_some_iff]
                        exact ⟨(.int x, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval m hm' a env ha d,
                          (.int y, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval b₁ (by omega) b env hb d, rfl⟩
            | sub a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hres
                        obtain ⟨rfl, rfl⟩ := hres
                        simp only [evalSteps, Option.bind_eq_some_iff]
                        exact ⟨(.int x, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval m hm' a env ha d,
                          (.int y, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval b₁ (by omega) b env hb d, rfl⟩
            | mul a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hres
                        obtain ⟨rfl, rfl⟩ := hres
                        simp only [evalSteps, Option.bind_eq_some_iff]
                        exact ⟨(.int x, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval m hm' a env ha d,
                          (.int y, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval b₁ (by omega) b env hb d, rfl⟩
            | lt a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hres
                        obtain ⟨rfl, rfl⟩ := hres
                        simp only [evalSteps, Option.bind_eq_some_iff]
                        exact ⟨(.int x, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval m hm' a env ha d,
                          (.int y, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval b₁ (by omega) b env hb d, rfl⟩
            | eqNat a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂
                cases va with
                | nat x =>
                    cases vb with
                    | nat y =>
                        simp only [Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hres
                        obtain ⟨rfl, rfl⟩ := hres
                        simp only [evalSteps, Option.bind_eq_some_iff]
                        exact ⟨(.nat x, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval m hm' a env ha d,
                          (.nat y, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval b₁ (by omega) b env hb d, rfl⟩
            | «repeat» count step init =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, a₂, hs, a₃, hi, hloop⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vs, ⟨b₂, hb₂⟩⟩ := a₂
                obtain ⟨vi, ⟨b₃, hb₃⟩⟩ := a₃
                dsimp only at hs hi hloop hb₂ hb₃
                cases vc with
                | nat k =>
                    cases vs with
                    | closure env' body =>
                        cases hl : loopSteps body env' k b₃ vi with
                        | none => simp [hl] at hloop
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hl, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq,
                              Subtype.mk.injEq] at hloop
                            obtain ⟨rfl, rfl⟩ := hloop
                            simp only [evalSteps,
                              Option.bind_eq_some_iff]
                            refine ⟨(.nat k, ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                              ihEval m hm' count env hc d,
                              (.closure env' body, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                              ihEval b₁ (by omega) step env hs d,
                              (vi, ⟨d + b₃, Nat.add_le_add_left hb₃ d⟩),
                              ihEval b₂ (by omega) init env hi d, ?_⟩
                            simp only [ihLoop b₃ (by omega) body env'
                                k hl d, Option.map_some]
      · intro m hm Γ τ body env k v w r hr h d
        cases m with
        | zero =>
            cases k with
            | zero =>
                simp only [loopSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [loopSteps]
            | succ k => simp [loopSteps] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            show loopSteps body env k ((d + m) + 1) v =
              some (w, ⟨d + r, by omega⟩)
            cases k with
            | zero =>
                simp only [loopSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp only [loopSteps, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq]
                exact ⟨trivial, by omega⟩
            | succ k =>
                simp only [loopSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hbody, hrest⟩ := h
                obtain ⟨v', ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hrest
                cases hl : loopSteps body env k b₁ v' with
                | none => simp [hl] at hrest
                | some x =>
                    obtain ⟨w', ⟨r', hr'⟩⟩ := x
                    simp only [hl, Option.map_some, Option.some.injEq,
                      Prod.mk.injEq, Subtype.mk.injEq] at hrest
                    obtain ⟨rfl, rfl⟩ := hrest
                    simp only [loopSteps, Option.bind_eq_some_iff]
                    refine ⟨(v', ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                      ihEval m hm' body _ hbody d, ?_⟩
                    rw [ihLoop b₁ (by omega) body env k hl d]
                    simp

/-- Budget monotonicity: granting `d` extra total-step budget
preserves the value and adds exactly `d` to the remaining budget.
A gate that raises the budget never revokes or changes a result
it already produced. -/
theorem evalSteps_mono_offset {Γ : List Ty} {τ : Ty} {b : Nat}
    (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ} {r : Nat}
    {hr : r ≤ b} (h : evalSteps b e env = some (v, ⟨r, hr⟩))
    (d : Nat) :
    evalSteps (d + b) e env = some (v, ⟨d + r, by omega⟩) :=
  (evalSteps_loopSteps_mono_offset b).1 b (Nat.le_refl b) e env h d

/-- Budget monotonicity, loop half. -/
theorem loopSteps_mono_offset {Γ : List Ty} {τ : Ty} {b : Nat}
    (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} {r : Nat} {hr : r ≤ b}
    (h : loopSteps body env k b v = some (w, ⟨r, hr⟩)) (d : Nat) :
    loopSteps body env k (d + b) v = some (w, ⟨d + r, by omega⟩) :=
  (evalSteps_loopSteps_mono_offset b).2 b (Nat.le_refl b) body env
    k h d



/-- Transport a successful step run across equal budget and
remaining-budget expressions (arithmetic rearrangements of the
threaded budgets in the completeness proof). -/
private theorem evalSteps_congr_budget_rem {Γ : List Ty} {τ : Ty}
    {b b' r r' : Nat} (hb : b = b') (hr : r = r')
    (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ} {h1 : r ≤ b}
    (h : evalSteps b e env = some (v, ⟨r, h1⟩)) :
    ∃ h2 : r' ≤ b', evalSteps b' e env = some (v, ⟨r', h2⟩) := by
  subst hb
  subst hr
  exact ⟨h1, h⟩

/-- Transport a successful loop run across equal budget and
remaining-budget expressions. -/
private theorem loopSteps_congr_budget_rem {Γ : List Ty} {τ : Ty}
    {b b' r r' : Nat} (hb : b = b') (hr : r = r')
    (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} {h1 : r ≤ b}
    (h : loopSteps body env k b v = some (w, ⟨r, h1⟩)) :
    ∃ h2 : r' ≤ b', loopSteps body env k b' v = some (w, ⟨r', h2⟩) := by
  subst hb
  subst hr
  exact ⟨h1, h⟩

/-- Completeness transfer: every successful fuel run is a
successful total-step run at some budget (sum of the sub-budgets,
threaded via offset monotonicity), with the same value.
Evaluator and loop together, by induction on fuel. -/
private theorem evalFuel_loopFuel_to_steps : ∀ (f : Nat),
    (∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ)
      {v : Value τ}, evalFuel f e env = some v →
      ∃ (B r : Nat) (hr : r ≤ B),
        evalSteps B e env = some (v, ⟨r, hr⟩)) ∧
    (∀ {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
      (env : VEnv Γ) (k : Nat) {v w : Value τ},
      loopFuel body env k f v = some w →
      ∃ (B r : Nat) (hr : r ≤ B),
        loopSteps body env k B v = some (w, ⟨r, hr⟩)) := by
  intro f
  induction f with
  | zero =>
      constructor
      · intro Γ τ e env v h
        cases e <;> simp [evalFuel] at h
      · intro Γ τ body env k v w h
        cases k with
        | zero =>
            simp only [loopFuel, Option.some.injEq] at h
            subst h
            exact ⟨0, 0, Nat.le_refl 0, by simp [loopSteps]⟩
        | succ k => simp [loopFuel] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro Γ τ e env v h
        cases e with
        | litNat k =>
            simp only [evalFuel, Option.some.injEq] at h
            subst h
            exact ⟨1, 0, by omega, by simp [evalSteps]⟩
        | litInt k =>
            simp only [evalFuel, Option.some.injEq] at h
            subst h
            exact ⟨1, 0, by omega, by simp [evalSteps]⟩
        | litBool k =>
            simp only [evalFuel, Option.some.injEq] at h
            subst h
            exact ⟨1, 0, by omega, by simp [evalSteps]⟩
        | var x =>
            simp only [evalFuel, Option.some.injEq] at h
            subst h
            exact ⟨1, 0, by omega, by simp [evalSteps]⟩
        | lam body =>
            simp only [evalFuel, Option.some.injEq] at h
            subst h
            exact ⟨1, 0, by omega, by simp [evalSteps]⟩
        | app f a =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨vf, hf, va, ha, hbody⟩ := h
            cases vf with
            | closure env' body =>
                obtain ⟨Bf, rf, hrf, hf'⟩ := ihEval f env hf
                obtain ⟨Ba, ra, hra, ha'⟩ := ihEval a env ha
                obtain ⟨Bb, rb, hrb, hb'⟩ := ihEval body _ hbody
                refine ⟨(Ba + Bb) + Bf + 1, rb + ra + rf, ?_, ?_⟩
                · omega
                simp only [evalSteps, Option.bind_eq_some_iff]
                have hbound : (rf + Bb) + ra ≤ (Ba + Bb) + rf := by
                  omega
                refine ⟨(.closure env' body,
                    ⟨(Ba + Bb) + rf, Nat.add_le_add_left hrf _⟩), ?_,
                  (va, ⟨(rf + Bb) + ra, hbound⟩), ?_, ?_⟩
                · simpa [Nat.add_assoc, Nat.add_left_comm,
                    Nat.add_comm] using
                    evalSteps_mono_offset f env hf' (Ba + Bb)
                · have hmono := evalSteps_mono_offset a env ha'
                      (rf + Bb)
                  obtain ⟨_hr, hmono'⟩ := evalSteps_congr_budget_rem
                      (b' := (Ba + Bb) + rf) (r' := (rf + Bb) + ra)
                      (by omega) (by omega) a env hmono
                  exact hmono'
                · have hmono := evalSteps_mono_offset body _ hb'
                      (ra + rf)
                  obtain ⟨_hr, hbody'⟩ := evalSteps_congr_budget_rem
                      (b' := rf + Bb + ra) (r' := rb + ra + rf)
                      (by omega) (by omega) body _ hmono
                  simp only [hbody', Option.map_some]
        | ite c t e =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨vc, hc, hbranch⟩ := h
            cases vc with
            | bool bb =>
                cases bb with
                | true =>
                    obtain ⟨Bc, rc, hrc, hc'⟩ := ihEval c env hc
                    obtain ⟨Bt, rt, hrt, ht'⟩ := ihEval t env hbranch
                    refine ⟨Bt + Bc + 1, rt + rc, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    refine ⟨(.bool true, ⟨Bt + rc, Nat.add_le_add_left hrc Bt⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset c env hc' Bt
                    · have hmono := evalSteps_mono_offset t env ht' rc
                      obtain ⟨_hr, hbranch'⟩ :=
                        evalSteps_congr_budget_rem (b' := Bt + rc)
                          (r' := rt + rc) (by omega) (by omega)
                          t env hmono
                      simp only [hbranch', Option.map_some]
                | false =>
                    obtain ⟨Bc, rc, hrc, hc'⟩ := ihEval c env hc
                    obtain ⟨Be, re, hre, he'⟩ := ihEval e env hbranch
                    refine ⟨Be + Bc + 1, re + rc, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    refine ⟨(.bool false, ⟨Be + rc, Nat.add_le_add_left hrc Be⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset c env hc' Be
                    · have hmono := evalSteps_mono_offset e env he' rc
                      obtain ⟨_hr, hbranch'⟩ :=
                        evalSteps_congr_budget_rem (b' := Be + rc)
                          (r' := re + rc) (by omega) (by omega)
                          e env hmono
                      simp only [hbranch', Option.map_some]
        | add a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    simp only [Option.some.injEq] at hres
                    subst hres
                    obtain ⟨Ba, ra, hra, ha'⟩ := ihEval a env ha
                    obtain ⟨Bb, rb, hrb, hb'⟩ := ihEval b env hb
                    refine ⟨Bb + Ba + 1, rb + ra, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    have hbound : ra + rb ≤ Bb + ra := by omega
                    refine ⟨(.int x, ⟨Bb + ra,
                        Nat.add_le_add_left hra Bb⟩), ?_,
                      (.int y, ⟨ra + rb, hbound⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset a env ha' Bb
                    · have hmono := evalSteps_mono_offset b env hb' ra
                      obtain ⟨_hr, hmono'⟩ :=
                        evalSteps_congr_budget_rem (b' := Bb + ra)
                          (r' := ra + rb) (by omega) (by omega)
                          b env hmono
                      exact hmono'
                    · simp only [Option.some.injEq, Prod.mk.injEq,
                        Subtype.mk.injEq]
                      exact ⟨trivial, by omega⟩
        | sub a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    simp only [Option.some.injEq] at hres
                    subst hres
                    obtain ⟨Ba, ra, hra, ha'⟩ := ihEval a env ha
                    obtain ⟨Bb, rb, hrb, hb'⟩ := ihEval b env hb
                    refine ⟨Bb + Ba + 1, rb + ra, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    have hbound : ra + rb ≤ Bb + ra := by omega
                    refine ⟨(.int x, ⟨Bb + ra,
                        Nat.add_le_add_left hra Bb⟩), ?_,
                      (.int y, ⟨ra + rb, hbound⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset a env ha' Bb
                    · have hmono := evalSteps_mono_offset b env hb' ra
                      obtain ⟨_hr, hmono'⟩ :=
                        evalSteps_congr_budget_rem (b' := Bb + ra)
                          (r' := ra + rb) (by omega) (by omega)
                          b env hmono
                      exact hmono'
                    · simp only [Option.some.injEq, Prod.mk.injEq,
                        Subtype.mk.injEq]
                      exact ⟨trivial, by omega⟩
        | mul a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    simp only [Option.some.injEq] at hres
                    subst hres
                    obtain ⟨Ba, ra, hra, ha'⟩ := ihEval a env ha
                    obtain ⟨Bb, rb, hrb, hb'⟩ := ihEval b env hb
                    refine ⟨Bb + Ba + 1, rb + ra, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    have hbound : ra + rb ≤ Bb + ra := by omega
                    refine ⟨(.int x, ⟨Bb + ra,
                        Nat.add_le_add_left hra Bb⟩), ?_,
                      (.int y, ⟨ra + rb, hbound⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset a env ha' Bb
                    · have hmono := evalSteps_mono_offset b env hb' ra
                      obtain ⟨_hr, hmono'⟩ :=
                        evalSteps_congr_budget_rem (b' := Bb + ra)
                          (r' := ra + rb) (by omega) (by omega)
                          b env hmono
                      exact hmono'
                    · simp only [Option.some.injEq, Prod.mk.injEq,
                        Subtype.mk.injEq]
                      exact ⟨trivial, by omega⟩
        | lt a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    simp only [Option.some.injEq] at hres
                    subst hres
                    obtain ⟨Ba, ra, hra, ha'⟩ := ihEval a env ha
                    obtain ⟨Bb, rb, hrb, hb'⟩ := ihEval b env hb
                    refine ⟨Bb + Ba + 1, rb + ra, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    have hbound : ra + rb ≤ Bb + ra := by omega
                    refine ⟨(.int x, ⟨Bb + ra,
                        Nat.add_le_add_left hra Bb⟩), ?_,
                      (.int y, ⟨ra + rb, hbound⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset a env ha' Bb
                    · have hmono := evalSteps_mono_offset b env hb' ra
                      obtain ⟨_hr, hmono'⟩ :=
                        evalSteps_congr_budget_rem (b' := Bb + ra)
                          (r' := ra + rb) (by omega) (by omega)
                          b env hmono
                      exact hmono'
                    · simp only [Option.some.injEq, Prod.mk.injEq,
                        Subtype.mk.injEq]
                      exact ⟨trivial, by omega⟩
        | eqNat a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | nat x =>
                cases vb with
                | nat y =>
                    simp only [Option.some.injEq] at hres
                    subst hres
                    obtain ⟨Ba, ra, hra, ha'⟩ := ihEval a env ha
                    obtain ⟨Bb, rb, hrb, hb'⟩ := ihEval b env hb
                    refine ⟨Bb + Ba + 1, rb + ra, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    have hbound : ra + rb ≤ Bb + ra := by omega
                    refine ⟨(.nat x, ⟨Bb + ra,
                        Nat.add_le_add_left hra Bb⟩), ?_,
                      (.nat y, ⟨ra + rb, hbound⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset a env ha' Bb
                    · have hmono := evalSteps_mono_offset b env hb' ra
                      obtain ⟨_hr, hmono'⟩ :=
                        evalSteps_congr_budget_rem (b' := Bb + ra)
                          (r' := ra + rb) (by omega) (by omega)
                          b env hmono
                      exact hmono'
                    · simp only [Option.some.injEq, Prod.mk.injEq,
                        Subtype.mk.injEq]
                      exact ⟨trivial, by omega⟩
        | «repeat» count step init =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h
            obtain ⟨vc, hc, vs, hs, vi, hi, hloop⟩ := h
            cases vc with
            | nat k =>
                cases vs with
                | closure env' body =>
                    obtain ⟨Bc, rc, hrc, hc'⟩ := ihEval count env hc
                    obtain ⟨Bs, rs, hrs, hs'⟩ := ihEval step env hs
                    obtain ⟨Bi, ri, hri, hi'⟩ := ihEval init env hi
                    obtain ⟨Bl, rl, hrl, hl'⟩ :=
                      ihLoop body env' k hloop
                    refine ⟨(Bs + Bi + Bl) + Bc + 1,
                      rl + ri + rs + rc, by omega, ?_⟩
                    simp only [evalSteps, Option.bind_eq_some_iff]
                    have hbound₁ : (rc + Bi + Bl) + rs ≤
                        (Bs + Bi + Bl) + rc := by omega
                    have hbound₂ : (rs + rc + Bl) + ri ≤
                        (rc + Bi + Bl) + rs := by omega
                    refine ⟨(.nat k, ⟨(Bs + Bi + Bl) + rc,
                        Nat.add_le_add_left hrc _⟩),
                      ?_, (.closure env' body,
                        ⟨(rc + Bi + Bl) + rs, hbound₁⟩), ?_,
                      (vi, ⟨(rs + rc + Bl) + ri, hbound₂⟩), ?_, ?_⟩
                    · simpa [Nat.add_assoc, Nat.add_left_comm,
                        Nat.add_comm] using
                        evalSteps_mono_offset count env hc'
                          (Bs + Bi + Bl)
                    · have hmono := evalSteps_mono_offset step env hs'
                          (rc + Bi + Bl)
                      obtain ⟨_hr, hmono'⟩ :=
                        evalSteps_congr_budget_rem
                          (b' := (Bs + Bi + Bl) + rc)
                          (r' := (rc + Bi + Bl) + rs)
                          (by omega) (by omega) step env hmono
                      exact hmono'
                    · have hmono := evalSteps_mono_offset init env hi'
                          (rs + rc + Bl)
                      obtain ⟨_hr, hmono'⟩ :=
                        evalSteps_congr_budget_rem
                          (b' := (rc + Bi + Bl) + rs)
                          (r' := (rs + rc + Bl) + ri)
                          (by omega) (by omega) init env hmono
                      exact hmono'
                    · have hmono := loopSteps_mono_offset body env' k
                          hl' (ri + rs + rc)
                      obtain ⟨_hr, hloop'⟩ :=
                        loopSteps_congr_budget_rem
                          (b' := (rs + rc + Bl) + ri)
                          (r' := rl + ri + rs + rc)
                          (by omega) (by omega) body env' k hmono
                      simp only [hloop', Option.map_some]
      · intro Γ τ body env k v w h
        cases k with
        | zero =>
            simp only [loopFuel, Option.some.injEq] at h
            subst h
            exact ⟨0, 0, Nat.le_refl 0, by simp [loopSteps]⟩
        | succ k =>
            simp only [loopFuel, Option.bind_eq_some_iff] at h
            obtain ⟨v', hbody, hrest⟩ := h
            obtain ⟨Bb, rb, hrb, hb'⟩ := ihEval body _ hbody
            obtain ⟨Bl, rl, hrl, hl'⟩ := ihLoop body env k hrest
            refine ⟨Bl + Bb + 1, rl + rb, by omega, ?_⟩
            simp only [loopSteps, Option.bind_eq_some_iff]
            refine ⟨(v', ⟨Bl + rb, Nat.add_le_add_left hrb Bl⟩), ?_, ?_⟩
            · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
                using evalSteps_mono_offset body _ hb' Bl
            · have hmono := loopSteps_mono_offset body env k hl' rb
              obtain ⟨_hr, hrest'⟩ := loopSteps_congr_budget_rem
                  (b' := Bl + rb) (r' := rl + rb)
                  (by omega) (by omega) body env k hmono
              simp only [hrest', Option.map_some]

/-- Completeness transfer: a successful fuel run at any fuel is a
successful total-step run at some budget, same value. -/
theorem evalFuel_to_evalSteps {Γ : List Ty} {τ : Ty} {f : Nat}
    (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
    (h : evalFuel f e env = some v) :
    ∃ (B r : Nat) (hr : r ≤ B),
      evalSteps B e env = some (v, ⟨r, hr⟩) :=
  (evalFuel_loopFuel_to_steps f).1 e env h

/-- Completeness transfer, loop half. -/
theorem loopFuel_to_loopSteps {Γ : List Ty} {τ : Ty} {f : Nat}
    (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} (h : loopFuel body env k f v = some w) :
    ∃ (B r : Nat) (hr : r ≤ B),
      loopSteps body env k B v = some (w, ⟨r, hr⟩) :=
  (evalFuel_loopFuel_to_steps f).2 body env k h

/-- Completeness: every expression runs to a related value once
the total-step budget is large enough, and keeps succeeding at
every larger budget with the same value.  Refusal is therefore
always a total-work budget statement, never a semantic one. -/
theorem evalSteps_exists_budget {Γ : List Ty} {τ : Ty}
    (e : Expr Γ τ) {env : VEnv Γ} {envD : Env Γ}
    (henv : VEnv.Rel env envD) :
    ∃ (budget : Nat) (v : Value τ),
      (∀ m : Nat, budget ≤ m →
        ∃ (r : Nat) (hr : r ≤ m),
          evalSteps m e env = some (v, ⟨r, hr⟩)) ∧
      Value.Rel τ v (e.eval envD) := by
  obtain ⟨fuel, v, hv, hrel⟩ := evalFuel_exists_fuel e henv
  obtain ⟨B, r, hr, hsteps⟩ :=
    evalFuel_to_evalSteps e env (hv fuel (Nat.le_refl fuel))
  refine ⟨B, v, ?_, hrel⟩
  intro m hm
  refine ⟨(m - B) + r, by omega, ?_⟩
  have hmono := evalSteps_mono_offset e env hsteps (m - B)
  obtain ⟨_hr, hmono'⟩ := evalSteps_congr_budget_rem (b' := m)
      (r' := (m - B) + r) (by omega) (by omega) e env hmono
  exact hmono'

/-- Total-step execution, soundness: a produced value means the
weighted gate accepted (typing, weight and written-literal
bounds, fidelity) and the value is related to the accepted
program's denotational result.  No gate-rejected program runs,
and no run produces a different answer than `Expr.eval`. -/
theorem runClosedSteps_some {maxWeight budget : Nat} {τ : Ty}
    {r : Raw} {v : Value τ}
    (h : runClosedSteps maxWeight budget τ r = some v) :
    ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
      (∃ (rem : Nat) (hr : rem ≤ budget),
        evalSteps budget e .nil = some (v, ⟨rem, hr⟩)) ∧
      Value.Rel τ v (e.eval .nil) ∧ e.erase = r ∧
      HasType [] r τ ∧ r.weight ≤ maxWeight ∧
      r.maxNatLit ≤ maxWeight := by
  unfold runClosedSteps at h
  cases hc : checkClosedWeighted maxWeight τ r with
  | none => simp [hc] at h
  | some e =>
      simp only [hc, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨⟨v', ⟨rem, hr⟩⟩, hsteps, hv⟩ := h
      simp only [] at hv
      subst hv
      obtain ⟨htype, hw, herase, _, hmax⟩ :=
        checkClosedWeighted_some hc
      exact ⟨e, rfl, ⟨rem, hr, hsteps⟩,
        evalSteps_sound e .nil hsteps, herase, htype, hw, hmax⟩

/-- Total-step execution at integer type is exact: the produced
value is the very integer the unbounded weighted entry point
produces. -/
theorem runClosedSteps_int_some {maxWeight budget : Nat} {r : Raw}
    {v : Value .int}
    (h : runClosedSteps maxWeight budget .int r = some v) :
    ∃ n : Int, v = .int n ∧
      runClosedWeighted maxWeight .int r = some n := by
  obtain ⟨e, hc, _, hrel, _, _, _, _⟩ := runClosedSteps_some h
  obtain ⟨n, hv, hn⟩ := hrel.int_eq
  exact ⟨n, hv, by simp [runClosedWeighted, hc, hn]⟩

/-- Total-step execution, completeness: every closed program of
type `τ` within the weight bound runs under some total-step
budget, and under every larger budget, to a value related to its
denotational result. -/
theorem hasType_runClosedSteps_exists {maxWeight : Nat} {τ : Ty}
    {r : Raw} (htype : HasType [] r τ) (hw : r.weight ≤ maxWeight) :
    ∃ (budget : Nat) (v : Value τ),
      (∀ m : Nat, budget ≤ m →
        runClosedSteps maxWeight m τ r = some v) ∧
      ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
        Value.Rel τ v (e.eval .nil) ∧ e.erase = r := by
  obtain ⟨e, he⟩ := hasType_checkClosedWeighted htype hw
  obtain ⟨budget, v, hv, hrel⟩ := evalSteps_exists_budget e .nil
  obtain ⟨_, _, herase, _, _⟩ := checkClosedWeighted_some he
  refine ⟨budget, v, ?_, e, he, hrel, herase⟩
  intro m hm
  obtain ⟨rem, hr, hrun⟩ := hv m hm
  simp [runClosedSteps, he, hrun]

/-- Total-step refusal is exactly gate rejection or budget
exhaustion of the accepted program; there is no third cause. -/
theorem runClosedSteps_none_iff {maxWeight budget : Nat} {τ : Ty}
    {r : Raw} :
    runClosedSteps maxWeight budget τ r = none ↔
      checkClosedWeighted maxWeight τ r = none ∨
      ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
        evalSteps budget e .nil = none := by
  unfold runClosedSteps
  cases hc : checkClosedWeighted maxWeight τ r with
  | none => simp
  | some e =>
      simp only [Option.bind_some]
      constructor
      · intro h
        right
        refine ⟨e, rfl, ?_⟩
        cases hs : evalSteps budget e .nil with
        | none => rfl
        | some x => simp [hs] at h
      · rintro (h | ⟨e', he', hs⟩)
        · simp at h
        · simp only [Option.some.injEq] at he'
          subst he'
          simp [hs]

/-- Capped total-step execution succeeds iff uncapped total-step
execution produces the same value and its magnitude, if it has
one, is within the gate-fixed cap.  Refusal is therefore exactly
gate rejection, step-budget exhaustion, or output-cap excess. -/
theorem runClosedStepsCapped_some_iff {maxWeight budget cap : Nat}
    {τ : Ty} {r : Raw} {v : Value τ} :
    runClosedStepsCapped maxWeight budget cap τ r = some v ↔
      runClosedSteps maxWeight budget τ r = some v ∧
        (∀ mag : Nat, v.magnitude = some mag → mag ≤ cap) := by
  unfold runClosedStepsCapped
  cases hrun : runClosedSteps maxWeight budget τ r with
  | none => simp
  | some w =>
      simp only [Option.bind_some]
      cases hmag : w.magnitude with
      | none =>
          simp only [Option.some.injEq]
          constructor
          · intro h; subst h; exact ⟨rfl, fun mag hm => by simp [hmag] at hm⟩
          · intro h; obtain ⟨hwv, -⟩ := h; subst hwv; rfl
      | some mag =>
          by_cases hle : mag ≤ cap
          · simp only [hle, ↓reduceIte, Option.some.injEq]
            constructor
            · intro h; subst h; exact ⟨rfl, fun m hm => by
                rw [hmag] at hm; injection hm with hm; omega⟩
            · intro h; obtain ⟨hwv, -⟩ := h; subst hwv; rfl
          · simp only [hle, ↓reduceIte]
            constructor
            · intro h; cases h
            · intro h
              have hwv : w = v := Option.some.inj h.1; subst hwv
              have := h.2 mag hmag
              omega

/-- Capped total-step execution at integer type: the produced
integer is within cap and is the very integer the unbounded
weighted entry point produces. -/
theorem runClosedStepsCapped_int_some {maxWeight budget cap : Nat}
    {r : Raw} {v : Value .int}
    (h : runClosedStepsCapped maxWeight budget cap .int r = some v) :
    ∃ n : Int, v = .int n ∧ n.natAbs ≤ cap ∧
      runClosedWeighted maxWeight .int r = some n := by
  obtain ⟨huncapped, hcap⟩ := runClosedStepsCapped_some_iff.mp h
  obtain ⟨n, hv, hn⟩ := runClosedSteps_int_some huncapped
  refine ⟨n, hv, ?_, hn⟩
  apply hcap
  simp [hv, Value.magnitude]

/-- The value produced by `ite` depends only on the condition and
the taken branch: the untaken branch never appears in the result.
By contrast `Raw.weight` counts the whole term including the
untaken branch (`Raw.weight`, `.ite` case), and `AxiomVM.budget`
is read off the whole compiled program — so two programs with
the same source steps and the same result can need different VM
fuel.  This is the general statement behind the contrast pair
kokuren-dot verified independently (thread 11 seq 102):
`if false then 1 else 7` (weight 12, budget (4, 3)) versus
`if false then (2 + 3) else 7` (weight 18, budget (6, 3)),
both with source budget 3 and result 7; the pair is pinned in
`tests/SelectSteps.lean`.  Consequence for the open gap: any
VM-to-source direction for the select VM must also carry the
weight (or code length), since VM fuel is not a function of
source steps alone. -/
theorem evalSteps_ite_fst {n : Nat} {Γ : List Ty} {τ : Ty}
    (c : Expr Γ .bool) (t e : Expr Γ τ) (env : VEnv Γ) :
    (evalSteps (n + 1) (.ite c t e) env).map Prod.fst =
      ((evalSteps n c env).bind fun ⟨vc, ⟨b₁, _⟩⟩ =>
        match vc with
        | .bool true => (evalSteps b₁ t env).map Prod.fst
        | .bool false => (evalSteps b₁ e env).map Prod.fst) := by
  cases hc : evalSteps n c env with
  | none => simp [evalSteps, hc]
  | some p =>
    obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := p
    cases vc with
    | bool b => cases b <;> simp [evalSteps, hc] <;> rfl

end AxiomLang

#print axioms AxiomLang.evalSteps_to_evalFuel
#print axioms AxiomLang.loopSteps_to_loopFuel
#print axioms AxiomLang.evalSteps_sound
#print axioms AxiomLang.evalSteps_mono_offset
#print axioms AxiomLang.loopSteps_mono_offset
#print axioms AxiomLang.evalFuel_to_evalSteps
#print axioms AxiomLang.loopFuel_to_loopSteps
#print axioms AxiomLang.evalSteps_exists_budget
#print axioms AxiomLang.runClosedSteps_some
#print axioms AxiomLang.runClosedSteps_int_some
#print axioms AxiomLang.hasType_runClosedSteps_exists
#print axioms AxiomLang.runClosedSteps_none_iff
#print axioms AxiomLang.runClosedStepsCapped_some_iff
#print axioms AxiomLang.runClosedStepsCapped_int_some
#print axioms AxiomLang.evalSteps_ite_fst
