import AxiomLang.Bounded
import AxiomProofs.Steps

/-!
# Intermediate magnitude cap: soundness, monotonicity, completeness

`evalBounded` (see `AxiomLang.Bounded`) refuses a run the moment
any produced base value exceeds the gate-fixed magnitude cap, so
repeated squaring cannot build an unbounded intermediate behind
an output-only cap (lane 3, `spec/ANTITHESIS.md` §L).

- `evalBounded_to_evalSteps` / `loopBounded_to_loopSteps`:
  success under `(budget, cap)` is `evalSteps` success at the
  same budget, same value, same remaining budget.  Composed with
  `evalSteps_sound`, the value is the denotational result at
  base types; the cap never changes the answer.
- `evalBounded_magnitude_le`: the produced value is within cap.
- `evalBounded_cap_mono` / `loopBounded_cap_mono`: raising the
  cap never revokes or changes a result.
- `evalSteps_to_evalBounded`: every successful `evalSteps` run
  succeeds under some cap; refusal is a cap statement, never a
  semantic one.
- `runClosedStepsBounded_some` / `_int_some` / `_none_iff`:
  the gate entry point, characterised exactly.

Arithmetic is pre-checked (`checkedAdd_eq_checkMagnitude`,
`checkedSub_eq_checkMagnitude`, `checkedMul_eq_checkMagnitude`),
so a refused sum, difference or product is never materialised.
Honest limits: closures carry no magnitude (captured values are
checked on lookup/production); this is not a VM-memory or
wall-clock bound and is not yet connected to VM instruction
fuel.
-/

namespace AxiomLang

/-- A passed magnitude check returns the value unchanged and
certifies its magnitude is within cap. -/
theorem checkMagnitude_some {cap : Nat} {τ : Ty} {v w : Value τ}
    (h : checkMagnitude cap v = some w) :
    w = v ∧ ∀ mag : Nat, v.magnitude = some mag → mag ≤ cap := by
  unfold checkMagnitude at h
  cases hmag : v.magnitude with
  | none =>
      simp only [hmag] at h
      exact ⟨(Option.some.inj h).symm,
        fun mag hm => by simp at hm⟩
  | some mag =>
      simp only [hmag] at h
      by_cases hle : mag ≤ cap
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        refine ⟨h.symm, fun m hm => ?_⟩
        injection hm with hm
        omega
      · simp only [hle, ↓reduceIte] at h
        cases h

/-- A value whose magnitude (0 for closures) fits the cap
passes the check unchanged. -/
theorem checkMagnitude_of_le {cap : Nat} {τ : Ty} {v : Value τ}
    (h : v.magnitude.getD 0 ≤ cap) :
    checkMagnitude cap v = some v := by
  unfold checkMagnitude
  cases hmag : v.magnitude with
  | none => rfl
  | some mag =>
      simp only [hmag, Option.getD_some] at h ⊢
      simp [h]

/-- The magnitude check is monotone in the cap. -/
theorem checkMagnitude_mono {cap cap' : Nat} {τ : Ty}
    {v w : Value τ} (hcap : cap ≤ cap')
    (h : checkMagnitude cap v = some w) :
    checkMagnitude cap' v = some w := by
  obtain ⟨rfl, hle⟩ := checkMagnitude_some h
  apply checkMagnitude_of_le
  cases hmag : w.magnitude with
  | none => simp
  | some mag =>
      simp only [Option.getD_some]
      exact Nat.le_trans (hle mag hmag) hcap


/-- `checkedMul` accepts exactly when the post-hoc magnitude
check on the product would: the division pre-check is neither
weaker (no over-cap product slips through) nor stronger (no
within-cap product is refused).  The operational gain is that
the refused branch never forms `x * y`. -/
theorem checkedMul_eq_checkMagnitude (cap : Nat) (x y : Int) :
    checkedMul cap x y = checkMagnitude cap (.int (x * y)) := by
  unfold checkedMul checkMagnitude Value.magnitude
  by_cases hy : y = 0
  · simp [hy]
  · have hy' : 0 < y.natAbs := Int.natAbs_pos.mpr hy
    by_cases h : x.natAbs ≤ cap / y.natAbs
    · have hprod : (x * y).natAbs ≤ cap := by
        rw [Int.natAbs_mul]
        exact (Nat.le_div_iff_mul_le hy').mp h
      simp [hy, h, hprod]
    · have hprod : ¬ (x * y).natAbs ≤ cap := by
        rw [Int.natAbs_mul]
        exact fun hle => h ((Nat.le_div_iff_mul_le hy').mpr hle)
      simp [hy, h, hprod]

/-- `checkedAdd` accepts exactly when the post-hoc magnitude
check on the sum would: the sign/magnitude pre-check is neither
weaker nor stronger.  The operational gain is that the refused
branch never forms `x + y`. -/
theorem checkedAdd_eq_checkMagnitude (cap : Nat) (x y : Int) :
    checkedAdd cap x y = checkMagnitude cap (.int (x + y)) := by
  unfold checkedAdd checkMagnitude Value.magnitude
  by_cases hsign : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)
  · by_cases h : y.natAbs ≤ cap ∧ x.natAbs ≤ cap - y.natAbs
    · have hsum : (x + y).natAbs ≤ cap := by omega
      simp [hsign, h, hsum]
    · have hsum : ¬ (x + y).natAbs ≤ cap := by omega
      simp [hsign, h, hsum]
  · by_cases h : x.natAbs - y.natAbs ≤ cap ∧
        y.natAbs - x.natAbs ≤ cap
    · have hsum : (x + y).natAbs ≤ cap := by omega
      simp [hsign, h, hsum]
    · have hsum : ¬ (x + y).natAbs ≤ cap := by omega
      simp only [hsign, h, hsum, ↓reduceIte]

/-- `checkedSub` accepts exactly when the post-hoc magnitude
check on the difference would; the refused branch never forms
`x - y`. -/
theorem checkedSub_eq_checkMagnitude (cap : Nat) (x y : Int) :
    checkedSub cap x y = checkMagnitude cap (.int (x - y)) := by
  unfold checkedSub
  rw [checkedAdd_eq_checkMagnitude]
  congr 2

/-- Soundness transfer, evaluator and loop together, for every
budget up to the induction bound. -/
private theorem evalBounded_loopBounded_to_steps : ∀ (b : Nat),
    (∀ (cap m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
      {r : {r : Nat // r ≤ m}},
      evalBounded cap m e env = some (v, r) →
      evalSteps m e env = some (v, r)) ∧
    (∀ (cap m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
      {v w : Value τ} {r : {r : Nat // r ≤ m}},
      loopBounded cap body env k m v = some (w, r) →
      loopSteps body env k m v = some (w, r)) := by
  intro b
  induction b with
  | zero =>
      constructor
      · intro cap m hm Γ τ e env v r h
        obtain rfl : m = 0 := by omega
        cases e <;> simp [evalBounded] at h
      · intro cap m hm Γ τ body env k v w r h
        obtain rfl : m = 0 := by omega
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            simp only [loopSteps]
            rw [← hxr]
        | succ k => simp [loopBounded] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro cap m hm Γ τ e env v r h
        cases m with
        | zero => cases e <;> simp [evalBounded] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            cases e with
            | litNat k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                simp only [evalSteps]
                rw [← hxr]
            | litInt k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                simp only [evalSteps]
                rw [← hxr]
            | litBool k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                simp only [evalSteps]
                rw [← hxr]
            | var x =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨y, hy, hyr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hy
                simp only [evalSteps]
                rw [← hyr]
            | lam body =>
                simp only [evalBounded] at h
                simp only [evalSteps]
                exact h
            | app f a =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hf, a₂, ha, hbody⟩ := h
                obtain ⟨vf, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨va, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at ha hb₂ hbody
                cases vf with
                | closure env' body =>
                    simp only [Option.map_eq_some_iff] at hbody
                    obtain ⟨x, hx, hxr⟩ := hbody
                    have hf' := ihEval cap m hm' f env hf
                    have ha' := ihEval cap b₁ (by omega) a env ha
                    have hx' := ihEval cap b₂ (by omega) body
                      (.cons va env') hx
                    simp only [evalSteps, hf', ha', hx',
                      Option.bind_some, Option.map_some]
                    rw [← hxr]
            | ite c t e =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                have hc' := ihEval cap m hm' c env hc
                cases vc with
                | bool cond =>
                    cases cond with
                    | true =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        have hx' := ihEval cap b₁ (by omega) t env hx
                        simp only [evalSteps, hc', hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
                    | false =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        have hx' := ihEval cap b₁ (by omega) e env hx
                        simp only [evalSteps, hc', hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
            | add a b =>
                simp only [evalBounded, checkedAdd_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, -⟩ := checkMagnitude_some hw
                        have ha' := ihEval cap m hm' a env ha
                        have hb' := ihEval cap b₁ (by omega) b env hb
                        simp only [evalSteps, ha', hb',
                          Option.bind_some]
                        rw [← hwr]
            | sub a b =>
                simp only [evalBounded, checkedSub_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, -⟩ := checkMagnitude_some hw
                        have ha' := ihEval cap m hm' a env ha
                        have hb' := ihEval cap b₁ (by omega) b env hb
                        simp only [evalSteps, ha', hb',
                          Option.bind_some]
                        rw [← hwr]
            | mul a b =>
                simp only [evalBounded, checkedMul_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, -⟩ := checkMagnitude_some hw
                        have ha' := ihEval cap m hm' a env ha
                        have hb' := ihEval cap b₁ (by omega) b env hb
                        simp only [evalSteps, ha', hb',
                          Option.bind_some]
                        rw [← hwr]
            | lt a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        have ha' := ihEval cap m hm' a env ha
                        have hb' := ihEval cap b₁ (by omega) b env hb
                        simp only [evalSteps, ha', hb',
                          Option.bind_some]
                        exact hres
            | eqNat a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | nat x =>
                    cases vb with
                    | nat y =>
                        have ha' := ihEval cap m hm' a env ha
                        have hb' := ihEval cap b₁ (by omega) b env hb
                        simp only [evalSteps, ha', hb',
                          Option.bind_some]
                        exact hres
            | «repeat» count step init =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, a₂, hs, a₃, hi, hloop⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vs, ⟨b₂, hb₂⟩⟩ := a₂
                obtain ⟨vi, ⟨b₃, hb₃⟩⟩ := a₃
                dsimp only at hs hi hloop
                cases vc with
                | nat k =>
                    cases vs with
                    | closure env' body =>
                        simp only [Option.map_eq_some_iff] at hloop
                        obtain ⟨x, hx, hxr⟩ := hloop
                        have hc' := ihEval cap m hm' count env hc
                        have hs' := ihEval cap b₁ (Nat.le_trans hb₁ hm') step env hs
                        have hi' := ihEval cap b₂ (Nat.le_trans (Nat.le_trans hb₂ hb₁) hm') init env hi
                        have hx' := ihLoop cap b₃ (Nat.le_trans (Nat.le_trans (Nat.le_trans hb₃ hb₂) hb₁) hm') body env' k hx
                        simp only [evalSteps, hc', hs', hi', hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
      · intro cap m hm Γ τ body env k v w r h
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            simp only [loopSteps]
            rw [← hxr]
        | succ k =>
            cases m with
            | zero => simp [loopBounded] at h
            | succ m =>
                have hm' : m ≤ n := by omega
                simp only [loopBounded, Option.bind_eq_some_iff] at h
                obtain ⟨x, hx, a₁, hbody, hloop⟩ := h
                obtain ⟨v', ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hloop
                simp only [Option.map_eq_some_iff] at hloop
                obtain ⟨y, hy, hyr⟩ := hloop
                have hbody' := ihEval cap m hm' body (.cons v env) hbody
                have hy' := ihLoop cap b₁ (by omega) body env k hy
                simp only [loopSteps, hbody', hy',
                  Option.bind_some, Option.map_some]
                rw [← hyr]

/-- Soundness transfer: bounded success is total-step success
at the same budget, same value, same remaining budget. -/
theorem evalBounded_to_evalSteps {cap b : Nat} {Γ : List Ty}
    {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
    {r : {r : Nat // r ≤ b}}
    (h : evalBounded cap b e env = some (v, r)) :
    evalSteps b e env = some (v, r) :=
  (evalBounded_loopBounded_to_steps b).1 cap b (Nat.le_refl b) e env h

/-- Soundness transfer, loop half. -/
theorem loopBounded_to_loopSteps {cap b : Nat} {Γ : List Ty}
    {τ : Ty} (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} {r : {r : Nat // r ≤ b}}
    (h : loopBounded cap body env k b v = some (w, r)) :
    loopSteps body env k b v = some (w, r) :=
  (evalBounded_loopBounded_to_steps b).2 cap b (Nat.le_refl b)
    body env k h


/-- Cap monotonicity and produced-value bound, evaluator and
loop together, for every budget up to the induction bound. -/
private theorem evalBounded_loopBounded_mono_mag : ∀ (b : Nat),
    (∀ (cap cap' m : Nat), cap ≤ cap' → m ≤ b →
      ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ)
      {v : Value τ} {r : {r : Nat // r ≤ m}},
      evalBounded cap m e env = some (v, r) →
      evalBounded cap' m e env = some (v, r) ∧
        ∀ mag : Nat, v.magnitude = some mag → mag ≤ cap) ∧
    (∀ (cap cap' m : Nat), cap ≤ cap' → m ≤ b →
      ∀ {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
      (env : VEnv Γ) (k : Nat) {v w : Value τ}
      {r : {r : Nat // r ≤ m}},
      loopBounded cap body env k m v = some (w, r) →
      loopBounded cap' body env k m v = some (w, r) ∧
        ∀ mag : Nat, w.magnitude = some mag → mag ≤ cap) := by
  intro b
  induction b with
  | zero =>
      constructor
      · intro cap cap' m _ hm Γ τ e env v r h
        obtain rfl : m = 0 := by omega
        cases e <;> simp [evalBounded] at h
      · intro cap cap' m hcap hm Γ τ body env k v w r h
        obtain rfl : m = 0 := by omega
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, hmag⟩ := checkMagnitude_some hx
            have hw' : w = _ := (congrArg Prod.fst hxr).symm
            subst hw'
            refine ⟨?_, hmag⟩
            simp only [loopBounded, checkMagnitude_mono hcap hx,
              Option.map_some]
            rw [← hxr]
        | succ k => simp [loopBounded] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro cap cap' m hcap hm Γ τ e env v r h
        cases m with
        | zero => cases e <;> simp [evalBounded] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            cases e with
            | litNat k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, hmag⟩ := checkMagnitude_some hx
                have hv : v = _ := (congrArg Prod.fst hxr).symm
                subst hv
                refine ⟨?_, hmag⟩
                simp only [evalBounded, checkMagnitude_mono hcap hx,
                  Option.map_some]
                rw [← hxr]
            | litInt k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, hmag⟩ := checkMagnitude_some hx
                have hv : v = _ := (congrArg Prod.fst hxr).symm
                subst hv
                refine ⟨?_, hmag⟩
                simp only [evalBounded, checkMagnitude_mono hcap hx,
                  Option.map_some]
                rw [← hxr]
            | litBool k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, hmag⟩ := checkMagnitude_some hx
                have hv : v = _ := (congrArg Prod.fst hxr).symm
                subst hv
                refine ⟨?_, hmag⟩
                simp only [evalBounded, checkMagnitude_mono hcap hx,
                  Option.map_some]
                rw [← hxr]
            | var x =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨y, hy, hyr⟩ := h
                obtain ⟨rfl, hmag⟩ := checkMagnitude_some hy
                have hv : v = _ := (congrArg Prod.fst hyr).symm
                subst hv
                refine ⟨?_, hmag⟩
                simp only [evalBounded, checkMagnitude_mono hcap hy,
                  Option.map_some]
                rw [← hyr]
            | lam body =>
                simp only [evalBounded] at h
                have hv : v = .closure env body :=
                  (congrArg Prod.fst (Option.some.inj h)).symm
                subst hv
                refine ⟨?_, fun mag hmag => by
                  simp [Value.magnitude] at hmag⟩
                simp only [evalBounded]
                exact h
            | app f a =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hf, a₂, ha, hbody⟩ := h
                obtain ⟨vf, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨va, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at ha hb₂ hbody
                cases vf with
                | closure env' body =>
                    simp only [Option.map_eq_some_iff] at hbody
                    obtain ⟨x, hx, hxr⟩ := hbody
                    obtain ⟨hf', -⟩ := ihEval cap cap' m hcap hm' f env hf
                    obtain ⟨ha', -⟩ :=
                      ihEval cap cap' b₁ hcap (by omega) a env ha
                    obtain ⟨hx', hmag⟩ := ihEval cap cap' b₂ hcap
                      (by omega) body (.cons va env') hx
                    have hv : v = x.1 := (congrArg Prod.fst hxr).symm
                    subst hv
                    refine ⟨?_, hmag⟩
                    simp only [evalBounded, hf', ha', hx',
                      Option.bind_some, Option.map_some]
                    rw [← hxr]
            | ite c t e =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                obtain ⟨hc', -⟩ := ihEval cap cap' m hcap hm' c env hc
                cases vc with
                | bool cond =>
                    cases cond with
                    | true =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        obtain ⟨hx', hmag⟩ := ihEval cap cap' b₁ hcap
                          (by omega) t env hx
                        have hv : v = x.1 := (congrArg Prod.fst hxr).symm
                        subst hv
                        refine ⟨?_, hmag⟩
                        simp only [evalBounded, hc', hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
                    | false =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        obtain ⟨hx', hmag⟩ := ihEval cap cap' b₁ hcap
                          (by omega) e env hx
                        have hv : v = x.1 := (congrArg Prod.fst hxr).symm
                        subst hv
                        refine ⟨?_, hmag⟩
                        simp only [evalBounded, hc', hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
            | add a b =>
                simp only [evalBounded, checkedAdd_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, hmag⟩ := checkMagnitude_some hw
                        have hv : v = _ := (congrArg Prod.fst hwr).symm
                        subst hv
                        obtain ⟨ha', -⟩ :=
                          ihEval cap cap' m hcap hm' a env ha
                        obtain ⟨hb', -⟩ := ihEval cap cap' b₁ hcap
                          (by omega) b env hb
                        refine ⟨?_, hmag⟩
                        simp only [evalBounded,
                          checkedAdd_eq_checkMagnitude,
                          ha', hb',
                          checkMagnitude_mono hcap hw,
                          Option.bind_some, Option.map_some]
                        rw [← hwr]
            | sub a b =>
                simp only [evalBounded, checkedSub_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, hmag⟩ := checkMagnitude_some hw
                        have hv : v = _ := (congrArg Prod.fst hwr).symm
                        subst hv
                        obtain ⟨ha', -⟩ :=
                          ihEval cap cap' m hcap hm' a env ha
                        obtain ⟨hb', -⟩ := ihEval cap cap' b₁ hcap
                          (by omega) b env hb
                        refine ⟨?_, hmag⟩
                        simp only [evalBounded,
                          checkedSub_eq_checkMagnitude,
                          ha', hb',
                          checkMagnitude_mono hcap hw,
                          Option.bind_some, Option.map_some]
                        rw [← hwr]
            | mul a b =>
                simp only [evalBounded, checkedMul_eq_checkMagnitude,
                  Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        obtain ⟨rfl, hmag⟩ := checkMagnitude_some hw
                        have hv : v = _ := (congrArg Prod.fst hwr).symm
                        subst hv
                        obtain ⟨ha', -⟩ :=
                          ihEval cap cap' m hcap hm' a env ha
                        obtain ⟨hb', -⟩ := ihEval cap cap' b₁ hcap
                          (by omega) b env hb
                        refine ⟨?_, hmag⟩
                        simp only [evalBounded,
                          checkedMul_eq_checkMagnitude, ha', hb',
                          checkMagnitude_mono hcap hw,
                          Option.bind_some, Option.map_some]
                        rw [← hwr]
            | lt a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        obtain ⟨ha', -⟩ :=
                          ihEval cap cap' m hcap hm' a env ha
                        obtain ⟨hb', -⟩ := ihEval cap cap' b₁ hcap
                          (by omega) b env hb
                        refine ⟨?_, fun mag hmag => by
                          simp only [Option.some.injEq] at hres
                          obtain ⟨rfl, -⟩ := hres
                          simp [Value.magnitude] at hmag
                          omega⟩
                        simp only [evalBounded, ha', hb',
                          Option.bind_some]
                        exact hres
            | eqNat a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | nat x =>
                    cases vb with
                    | nat y =>
                        obtain ⟨ha', -⟩ :=
                          ihEval cap cap' m hcap hm' a env ha
                        obtain ⟨hb', -⟩ := ihEval cap cap' b₁ hcap
                          (by omega) b env hb
                        refine ⟨?_, fun mag hmag => by
                          simp only [Option.some.injEq] at hres
                          obtain ⟨rfl, -⟩ := hres
                          simp [Value.magnitude] at hmag
                          omega⟩
                        simp only [evalBounded, ha', hb',
                          Option.bind_some]
                        exact hres
            | «repeat» count step init =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, a₂, hs, a₃, hi, hloop⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vs, ⟨b₂, hb₂⟩⟩ := a₂
                obtain ⟨vi, ⟨b₃, hb₃⟩⟩ := a₃
                dsimp only at hs hi hloop
                cases vc with
                | nat k =>
                    cases vs with
                    | closure env' body =>
                        simp only [Option.map_eq_some_iff] at hloop
                        obtain ⟨x, hx, hxr⟩ := hloop
                        obtain ⟨hc', -⟩ :=
                          ihEval cap cap' m hcap hm' count env hc
                        obtain ⟨hs', -⟩ := ihEval cap cap' b₁ hcap
                          (Nat.le_trans hb₁ hm') step env hs
                        obtain ⟨hi', -⟩ := ihEval cap cap' b₂ hcap
                          (Nat.le_trans (Nat.le_trans hb₂ hb₁) hm')
                          init env hi
                        obtain ⟨hx', hmag⟩ := ihLoop cap cap' b₃ hcap
                          (Nat.le_trans
                            (Nat.le_trans (Nat.le_trans hb₃ hb₂) hb₁)
                            hm') body env' k hx
                        have hv : v = x.1 := (congrArg Prod.fst hxr).symm
                        subst hv
                        refine ⟨?_, hmag⟩
                        simp only [evalBounded, hc', hs', hi', hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
      · intro cap cap' m hcap hm Γ τ body env k v w r h
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, hmag⟩ := checkMagnitude_some hx
            have hw' : w = _ := (congrArg Prod.fst hxr).symm
            subst hw'
            refine ⟨?_, hmag⟩
            simp only [loopBounded, checkMagnitude_mono hcap hx,
              Option.map_some]
            rw [← hxr]
        | succ k =>
            cases m with
            | zero => simp [loopBounded] at h
            | succ m =>
                have hm' : m ≤ n := by omega
                simp only [loopBounded, Option.bind_eq_some_iff] at h
                obtain ⟨x, hx, a₁, hbody, hloop⟩ := h
                obtain ⟨v', ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hloop
                simp only [Option.map_eq_some_iff] at hloop
                obtain ⟨y, hy, hyr⟩ := hloop
                obtain ⟨hbody', -⟩ := ihEval cap cap' m hcap hm'
                  body (.cons v env) hbody
                obtain ⟨hy', hmag⟩ := ihLoop cap cap' b₁ hcap
                  (by omega) body env k hy
                have hw' : w = y.1 := (congrArg Prod.fst hyr).symm
                subst hw'
                refine ⟨?_, hmag⟩
                simp only [loopBounded, checkMagnitude_mono hcap hx,
                  hbody', hy', Option.bind_some, Option.map_some]
                rw [← hyr]

/-- Cap monotonicity: raising the cap never revokes or changes
a bounded result. -/
theorem evalBounded_cap_mono {cap cap' b : Nat} (hcap : cap ≤ cap')
    {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ)
    {v : Value τ} {r : {r : Nat // r ≤ b}}
    (h : evalBounded cap b e env = some (v, r)) :
    evalBounded cap' b e env = some (v, r) :=
  ((evalBounded_loopBounded_mono_mag b).1 cap cap' b hcap
    (Nat.le_refl b) e env h).1

/-- Cap monotonicity, loop half. -/
theorem loopBounded_cap_mono {cap cap' b : Nat} (hcap : cap ≤ cap')
    {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
    (env : VEnv Γ) (k : Nat) {v w : Value τ}
    {r : {r : Nat // r ≤ b}}
    (h : loopBounded cap body env k b v = some (w, r)) :
    loopBounded cap' body env k b v = some (w, r) :=
  ((evalBounded_loopBounded_mono_mag b).2 cap cap' b hcap
    (Nat.le_refl b) body env k h).1

/-- The produced value's magnitude is within the cap. -/
theorem evalBounded_magnitude_le {cap b : Nat} {Γ : List Ty}
    {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
    {r : {r : Nat // r ≤ b}}
    (h : evalBounded cap b e env = some (v, r)) :
    ∀ mag : Nat, v.magnitude = some mag → mag ≤ cap :=
  ((evalBounded_loopBounded_mono_mag b).1 cap cap b (Nat.le_refl cap)
    (Nat.le_refl b) e env h).2

/-- The loop result's magnitude is within the cap. -/
theorem loopBounded_magnitude_le {cap b : Nat} {Γ : List Ty}
    {τ : Ty} (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} {r : {r : Nat // r ≤ b}}
    (h : loopBounded cap body env k b v = some (w, r)) :
    ∀ mag : Nat, w.magnitude = some mag → mag ≤ cap :=
  ((evalBounded_loopBounded_mono_mag b).2 cap cap b (Nat.le_refl cap)
    (Nat.le_refl b) body env k h).2


/-- Completeness in the cap, evaluator and loop together:
every successful total-step run succeeds under some magnitude
cap (the maximum magnitude it actually produces). -/
private theorem evalSteps_loopSteps_to_bounded : ∀ (b : Nat),
    (∀ (m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
      {r : {r : Nat // r ≤ m}},
      evalSteps m e env = some (v, r) →
      ∃ cap : Nat, evalBounded cap m e env = some (v, r)) ∧
    (∀ (m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
      {v w : Value τ} {r : {r : Nat // r ≤ m}},
      loopSteps body env k m v = some (w, r) →
      ∃ cap : Nat, loopBounded cap body env k m v = some (w, r)) := by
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
            simp only [loopSteps, Option.some.injEq] at h
            refine ⟨v.magnitude.getD 0, ?_⟩
            simp only [loopBounded, checkMagnitude_of_le (Nat.le_refl _),
              Option.map_some]
            rw [← h]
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
                simp only [evalSteps, Option.some.injEq] at h
                refine ⟨k, ?_⟩
                simp only [evalBounded,
                  checkMagnitude_of_le (v := .nat k) (Nat.le_refl k), Option.map_some]
                rw [← h]
            | litInt k =>
                simp only [evalSteps, Option.some.injEq] at h
                refine ⟨k.natAbs, ?_⟩
                simp only [evalBounded,
                  checkMagnitude_of_le (v := .int k) (Nat.le_refl k.natAbs), Option.map_some]
                rw [← h]
            | litBool k =>
                simp only [evalSteps, Option.some.injEq] at h
                refine ⟨0, ?_⟩
                simp only [evalBounded,
                  checkMagnitude_of_le (v := .bool k) (Nat.le_refl 0), Option.map_some]
                rw [← h]
            | var x =>
                simp only [evalSteps, Option.some.injEq] at h
                refine ⟨(x.lookupV env).magnitude.getD 0, ?_⟩
                simp only [evalBounded,
                  checkMagnitude_of_le (Nat.le_refl _), Option.map_some]
                rw [← h]
            | lam body =>
                simp only [evalSteps] at h
                exact ⟨0, by simp only [evalBounded]; exact h⟩
            | app f a =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hf, a₂, ha, hbody⟩ := h
                obtain ⟨vf, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨va, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at ha hb₂ hbody
                cases vf with
                | closure env' body =>
                    simp only [Option.map_eq_some_iff] at hbody
                    obtain ⟨x, hx, hxr⟩ := hbody
                    obtain ⟨cf, hf'⟩ := ihEval m hm' f env hf
                    obtain ⟨ca, ha'⟩ := ihEval b₁ (by omega) a env ha
                    obtain ⟨cb, hx'⟩ := ihEval b₂ (by omega) body
                      (.cons va env') hx
                    refine ⟨max (max cf ca) cb, ?_⟩
                    simp only [evalBounded,
                      evalBounded_cap_mono (cap' := max (max cf ca) cb) (e := f) (env := env)
                        (by omega) hf',
                      evalBounded_cap_mono (cap' := max (max cf ca) cb) (e := a) (env := env)
                        (by omega) ha',
                      evalBounded_cap_mono (cap' := max (max cf ca) cb) (e := body)
                        (env := .cons va env') (by omega) hx',
                      Option.bind_some, Option.map_some]
                    rw [← hxr]
            | ite c t e =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                obtain ⟨cc, hc'⟩ := ihEval m hm' c env hc
                cases vc with
                | bool cond =>
                    cases cond with
                    | true =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        obtain ⟨ct, hx'⟩ :=
                          ihEval b₁ (by omega) t env hx
                        refine ⟨max cc ct, ?_⟩
                        simp only [evalBounded,
                          evalBounded_cap_mono (cap' := max cc ct) (e := c) (env := env)
                            (by omega) hc',
                          evalBounded_cap_mono (cap' := max cc ct) (e := t) (env := env)
                            (by omega) hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
                    | false =>
                        simp only [Option.map_eq_some_iff] at hbranch
                        obtain ⟨x, hx, hxr⟩ := hbranch
                        obtain ⟨ce, hx'⟩ :=
                          ihEval b₁ (by omega) e env hx
                        refine ⟨max cc ce, ?_⟩
                        simp only [evalBounded,
                          evalBounded_cap_mono (cap' := max cc ce) (e := c) (env := env)
                            (by omega) hc',
                          evalBounded_cap_mono (cap' := max cc ce) (e := e) (env := env)
                            (by omega) hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
            | add a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        obtain ⟨ca, ha'⟩ := ihEval m hm' a env ha
                        obtain ⟨cb, hb'⟩ :=
                          ihEval b₁ (by omega) b env hb
                        refine ⟨max (max ca cb) (x + y).natAbs, ?_⟩
                        simp only [evalBounded, checkedAdd_eq_checkMagnitude,
                          evalBounded_cap_mono (cap' := max (max ca cb) (x + y).natAbs) (e := a) (env := env)
                            (by omega) ha',
                          evalBounded_cap_mono (cap' := max (max ca cb) (x + y).natAbs) (e := b) (env := env)
                            (by omega) hb',
                          checkMagnitude_of_le (cap := max (max ca cb) (x + y).natAbs) (v := .int (x + y)) (by
                            simp only [Value.magnitude,
                              Option.getD_some]; omega),
                          Option.bind_some, Option.map_some]
                        exact hres
            | sub a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        obtain ⟨ca, ha'⟩ := ihEval m hm' a env ha
                        obtain ⟨cb, hb'⟩ :=
                          ihEval b₁ (by omega) b env hb
                        refine ⟨max (max ca cb) (x - y).natAbs, ?_⟩
                        simp only [evalBounded, checkedSub_eq_checkMagnitude,
                          evalBounded_cap_mono (cap' := max (max ca cb) (x - y).natAbs) (e := a) (env := env)
                            (by omega) ha',
                          evalBounded_cap_mono (cap' := max (max ca cb) (x - y).natAbs) (e := b) (env := env)
                            (by omega) hb',
                          checkMagnitude_of_le (cap := max (max ca cb) (x - y).natAbs) (v := .int (x - y)) (by
                            simp only [Value.magnitude,
                              Option.getD_some]; omega),
                          Option.bind_some, Option.map_some]
                        exact hres
            | mul a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        obtain ⟨ca, ha'⟩ := ihEval m hm' a env ha
                        obtain ⟨cb, hb'⟩ :=
                          ihEval b₁ (by omega) b env hb
                        refine ⟨max (max ca cb) (x * y).natAbs, ?_⟩
                        simp only [evalBounded,
                          checkedMul_eq_checkMagnitude,
                          evalBounded_cap_mono (cap' := max (max ca cb) (x * y).natAbs) (e := a) (env := env)
                            (by omega) ha',
                          evalBounded_cap_mono (cap' := max (max ca cb) (x * y).natAbs) (e := b) (env := env)
                            (by omega) hb',
                          checkMagnitude_of_le (cap := max (max ca cb) (x * y).natAbs) (v := .int (x * y)) (by
                            simp only [Value.magnitude,
                              Option.getD_some]; omega),
                          Option.bind_some, Option.map_some]
                        exact hres
            | lt a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        obtain ⟨ca, ha'⟩ := ihEval m hm' a env ha
                        obtain ⟨cb, hb'⟩ :=
                          ihEval b₁ (by omega) b env hb
                        refine ⟨max ca cb, ?_⟩
                        simp only [evalBounded,
                          evalBounded_cap_mono (cap' := max ca cb) (e := a) (env := env)
                            (by omega) ha',
                          evalBounded_cap_mono (cap' := max ca cb) (e := b) (env := env)
                            (by omega) hb',
                          Option.bind_some]
                        exact hres
            | eqNat a b =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | nat x =>
                    cases vb with
                    | nat y =>
                        obtain ⟨ca, ha'⟩ := ihEval m hm' a env ha
                        obtain ⟨cb, hb'⟩ :=
                          ihEval b₁ (by omega) b env hb
                        refine ⟨max ca cb, ?_⟩
                        simp only [evalBounded,
                          evalBounded_cap_mono (cap' := max ca cb) (e := a) (env := env)
                            (by omega) ha',
                          evalBounded_cap_mono (cap' := max ca cb) (e := b) (env := env)
                            (by omega) hb',
                          Option.bind_some]
                        exact hres
            | «repeat» count step init =>
                simp only [evalSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, a₂, hs, a₃, hi, hloop⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vs, ⟨b₂, hb₂⟩⟩ := a₂
                obtain ⟨vi, ⟨b₃, hb₃⟩⟩ := a₃
                dsimp only at hs hi hloop
                cases vc with
                | nat k =>
                    cases vs with
                    | closure env' body =>
                        simp only [Option.map_eq_some_iff] at hloop
                        obtain ⟨x, hx, hxr⟩ := hloop
                        obtain ⟨cc, hc'⟩ := ihEval m hm' count env hc
                        obtain ⟨cs, hs'⟩ := ihEval b₁
                          (Nat.le_trans hb₁ hm') step env hs
                        obtain ⟨ci, hi'⟩ := ihEval b₂
                          (Nat.le_trans (Nat.le_trans hb₂ hb₁) hm')
                          init env hi
                        obtain ⟨cl, hx'⟩ := ihLoop b₃
                          (Nat.le_trans
                            (Nat.le_trans (Nat.le_trans hb₃ hb₂) hb₁)
                            hm') body env' k hx
                        refine ⟨max (max (max cc cs) ci) cl, ?_⟩
                        simp only [evalBounded,
                          evalBounded_cap_mono (cap' := max (max (max cc cs) ci) cl) (e := count) (env := env)
                            (by omega) hc',
                          evalBounded_cap_mono (cap' := max (max (max cc cs) ci) cl) (e := step) (env := env)
                            (by omega) hs',
                          evalBounded_cap_mono (cap' := max (max (max cc cs) ci) cl) (e := init) (env := env)
                            (by omega) hi',
                          loopBounded_cap_mono (cap' := max (max (max cc cs) ci) cl) (body := body)
                            (env := env') (k := k) (by omega) hx',
                          Option.bind_some, Option.map_some]
                        rw [← hxr]
      · intro m hm Γ τ body env k v w r h
        cases k with
        | zero =>
            simp only [loopSteps, Option.some.injEq] at h
            refine ⟨v.magnitude.getD 0, ?_⟩
            simp only [loopBounded, checkMagnitude_of_le (Nat.le_refl _),
              Option.map_some]
            rw [← h]
        | succ k =>
            cases m with
            | zero => simp [loopSteps] at h
            | succ m =>
                have hm' : m ≤ n := by omega
                simp only [loopSteps, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hbody, hloop⟩ := h
                obtain ⟨v', ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hloop
                simp only [Option.map_eq_some_iff] at hloop
                obtain ⟨y, hy, hyr⟩ := hloop
                obtain ⟨cb, hbody'⟩ :=
                  ihEval m hm' body (.cons v env) hbody
                obtain ⟨cl, hy'⟩ := ihLoop b₁ (by omega) body env k hy
                refine ⟨max (max cb cl) (v.magnitude.getD 0), ?_⟩
                simp only [loopBounded,
                  checkMagnitude_of_le (cap := max (max cb cl) (v.magnitude.getD 0)) (v := v) (by omega),
                  evalBounded_cap_mono (cap' := max (max cb cl) (v.magnitude.getD 0)) (e := body)
                    (env := .cons v env) (by omega) hbody',
                  loopBounded_cap_mono (cap' := max (max cb cl) (v.magnitude.getD 0)) (body := body) (env := env)
                    (k := k) (by omega) hy',
                  Option.bind_some, Option.map_some]
                rw [← hyr]

/-- Completeness in the cap: every successful total-step run
succeeds under some magnitude cap, same value and remaining
budget.  Bounded refusal is therefore always a cap statement,
never a semantic one. -/
theorem evalSteps_to_evalBounded {b : Nat} {Γ : List Ty}
    {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
    {r : {r : Nat // r ≤ b}}
    (h : evalSteps b e env = some (v, r)) :
    ∃ cap : Nat, evalBounded cap b e env = some (v, r) :=
  (evalSteps_loopSteps_to_bounded b).1 b (Nat.le_refl b) e env h

/-- Completeness in the cap, loop half. -/
theorem loopSteps_to_loopBounded {b : Nat} {Γ : List Ty}
    {τ : Ty} (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} {r : {r : Nat // r ≤ b}}
    (h : loopSteps body env k b v = some (w, r)) :
    ∃ cap : Nat, loopBounded cap body env k b v = some (w, r) :=
  (evalSteps_loopSteps_to_bounded b).2 b (Nat.le_refl b) body env k h

/-- Bounded execution, soundness: a produced value means the
weighted gate accepted, the value is related to the accepted
program's denotational result, and its magnitude is within
cap.  Every intermediate base value was likewise within cap
at production (by construction of `evalBounded`). -/
theorem runClosedStepsBounded_some {maxWeight budget cap : Nat}
    {τ : Ty} {r : Raw} {v : Value τ}
    (h : runClosedStepsBounded maxWeight budget cap τ r = some v) :
    ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
      (∃ (rem : Nat) (hr : rem ≤ budget),
        evalBounded cap budget e .nil = some (v, ⟨rem, hr⟩)) ∧
      Value.Rel τ v (e.eval .nil) ∧
      (∀ mag : Nat, v.magnitude = some mag → mag ≤ cap) ∧
      e.erase = r ∧ HasType [] r τ ∧ r.weight ≤ maxWeight ∧
      r.maxNatLit ≤ maxWeight := by
  unfold runClosedStepsBounded at h
  cases hc : checkClosedWeighted maxWeight τ r with
  | none => simp [hc] at h
  | some e =>
      simp only [hc, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨⟨v', ⟨rem, hr⟩⟩, hbounded, hv⟩ := h
      simp only [] at hv
      subst hv
      obtain ⟨htype, hw, herase, _, hmax⟩ :=
        checkClosedWeighted_some hc
      exact ⟨e, rfl, ⟨rem, hr, hbounded⟩,
        evalSteps_sound e .nil
          (evalBounded_to_evalSteps e .nil hbounded),
        evalBounded_magnitude_le e .nil hbounded,
        herase, htype, hw, hmax⟩

/-- Bounded execution at integer type is exact and within cap:
the produced integer is the very integer the unbounded
weighted entry point produces, with `natAbs ≤ cap`. -/
theorem runClosedStepsBounded_int_some {maxWeight budget cap : Nat}
    {r : Raw} {v : Value .int}
    (h : runClosedStepsBounded maxWeight budget cap .int r = some v) :
    ∃ n : Int, v = .int n ∧ n.natAbs ≤ cap ∧
      runClosedWeighted maxWeight .int r = some n := by
  obtain ⟨e, hc, ⟨rem, hr, hbounded⟩, hrel, hmag, -, -, -, -⟩ :=
    runClosedStepsBounded_some h
  obtain ⟨n, hv, hn⟩ := hrel.int_eq
  refine ⟨n, hv, ?_, by simp [runClosedWeighted, hc, hn]⟩
  apply hmag
  simp [hv, Value.magnitude]

/-- Bounded refusal is exactly gate rejection or bounded-run
refusal (budget exhaustion or an over-cap intermediate/final
value) of the accepted program; there is no third cause. -/
theorem runClosedStepsBounded_none_iff {maxWeight budget cap : Nat}
    {τ : Ty} {r : Raw} :
    runClosedStepsBounded maxWeight budget cap τ r = none ↔
      checkClosedWeighted maxWeight τ r = none ∨
      ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
        evalBounded cap budget e .nil = none := by
  unfold runClosedStepsBounded
  cases hc : checkClosedWeighted maxWeight τ r with
  | none => simp
  | some e =>
      simp only [Option.bind_some]
      constructor
      · intro h
        right
        refine ⟨e, rfl, ?_⟩
        cases hs : evalBounded cap budget e .nil with
        | none => rfl
        | some x => simp [hs] at h
      · rintro (h | ⟨e', he', hs⟩)
        · simp at h
        · simp only [Option.some.injEq] at he'
          subst he'
          simp [hs]

/-- Bounded execution, completeness: every closed program of
type `τ` within the weight bound runs under some total-step
budget and some magnitude cap (and every larger budget/cap
pair, by the two monotonicities) to a value related to its
denotational result. -/
theorem hasType_runClosedStepsBounded_exists {maxWeight : Nat}
    {τ : Ty} {r : Raw} (htype : HasType [] r τ)
    (hw : r.weight ≤ maxWeight) :
    ∃ (budget cap : Nat) (v : Value τ),
      runClosedStepsBounded maxWeight budget cap τ r = some v ∧
      ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
        Value.Rel τ v (e.eval .nil) ∧ e.erase = r := by
  obtain ⟨budget, v, hv, e, he, hrel, herase⟩ :=
    hasType_runClosedSteps_exists htype hw
  obtain ⟨rem, hr, hsteps⟩ : ∃ (rem : Nat) (hr : rem ≤ budget),
      evalSteps budget e .nil = some (v, ⟨rem, hr⟩) := by
    have hrun := hv budget (Nat.le_refl budget)
    unfold runClosedSteps at hrun
    rw [he] at hrun
    simp only [Option.bind_some, Option.map_eq_some_iff] at hrun
    obtain ⟨⟨v', ⟨rem, hr⟩⟩, hs, hv'⟩ := hrun
    simp only [] at hv'
    subst hv'
    exact ⟨rem, hr, hs⟩
  obtain ⟨cap, hbounded⟩ := evalSteps_to_evalBounded e .nil hsteps
  refine ⟨budget, cap, v, ?_, e, he, hrel, herase⟩
  simp [runClosedStepsBounded, he, hbounded]

/-- Budget monotonicity with exact remaining-budget offset for the
magnitude-capped evaluator and loop together (strengthened to all
`m ≤ b` as in the cap monotonicity proof).  The cap is fixed: every
magnitude check that passed at budget `m` passes identically at
`d + m`, because checks do not depend on the budget. -/
private theorem evalBounded_loopBounded_mono_offset : ∀ (b : Nat),
    (∀ (cap m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ} {r : Nat}
      {hr : r ≤ m},
      evalBounded cap m e env = some (v, ⟨r, hr⟩) → ∀ (d : Nat),
      evalBounded cap (d + m) e env = some (v, ⟨d + r, by omega⟩)) ∧
    (∀ (cap m : Nat), m ≤ b → ∀ {Γ : List Ty} {τ : Ty}
      (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
      {v w : Value τ} {r : Nat} {hr : r ≤ m},
      loopBounded cap body env k m v = some (w, ⟨r, hr⟩) →
      ∀ (d : Nat),
      loopBounded cap body env k (d + m) v =
        some (w, ⟨d + r, by omega⟩)) := by
  intro b
  induction b with
  | zero =>
      constructor
      · intro cap m hm Γ τ e env v r hr h d
        obtain rfl : m = 0 := by omega
        cases e <;> simp [evalBounded] at h
      · intro cap m hm Γ τ body env k v w r hr h d
        obtain rfl : m = 0 := by omega
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxr
            obtain ⟨rfl, rfl⟩ := hxr
            simp [loopBounded, hx]
        | succ k => simp [loopBounded] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro cap m hm Γ τ e env v r hr h d
        cases m with
        | zero => cases e <;> simp [evalBounded] at h
        | succ m =>
            have hm' : m ≤ n := by omega
            show evalBounded cap ((d + m) + 1) e env =
              some (v, ⟨d + r, by omega⟩)
            cases e with
            | litNat k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxr
                obtain ⟨rfl, rfl⟩ := hxr
                simp [evalBounded, hx]
            | litInt k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxr
                obtain ⟨rfl, rfl⟩ := hxr
                simp [evalBounded, hx]
            | litBool k =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨x, hx, hxr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxr
                obtain ⟨rfl, rfl⟩ := hxr
                simp [evalBounded, hx]
            | var x =>
                simp only [evalBounded, Option.map_eq_some_iff] at h
                obtain ⟨y, hy, hyr⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hy
                simp only [Prod.mk.injEq, Subtype.mk.injEq] at hyr
                obtain ⟨rfl, rfl⟩ := hyr
                simp [evalBounded, hy]
            | lam body =>
                simp only [evalBounded, Option.some.injEq,
                  Prod.mk.injEq, Subtype.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [evalBounded]
            | app f a =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hf, a₂, ha, hbody⟩ := h
                obtain ⟨vf, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨va, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at ha hb₂ hbody
                cases vf with
                | closure env' body =>
                    cases hb : evalBounded cap b₂ body
                        (.cons va env') with
                    | none => simp [hb] at hbody
                    | some x =>
                        obtain ⟨v', ⟨r', hr'⟩⟩ := x
                        simp only [hb, Option.map_some,
                          Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hbody
                        obtain ⟨rfl, rfl⟩ := hbody
                        simp only [evalBounded, Option.bind_eq_some_iff]
                        refine ⟨(.closure env' body,
                            ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval cap m hm' f env hf d,
                          (va, ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval cap b₁ (by omega) a env ha d, ?_⟩
                        simp only [ihEval cap b₂ (by omega) body _
                          hb d, Option.map_some]
            | ite c t e =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, hbranch⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hbranch
                cases vc with
                | bool bb =>
                    cases bb with
                    | true =>
                        cases hb : evalBounded cap b₁ t env with
                        | none => simp [hb] at hbranch
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hb, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq,
                              Subtype.mk.injEq] at hbranch
                            obtain ⟨rfl, rfl⟩ := hbranch
                            simp only [evalBounded,
                              Option.bind_eq_some_iff]
                            refine ⟨(.bool true,
                                ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                              ihEval cap m hm' c env hc d, ?_⟩
                            rw [ihEval cap b₁ (by omega) t env hb d]
                            simp
                    | false =>
                        cases hb : evalBounded cap b₁ e env with
                        | none => simp [hb] at hbranch
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hb, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq,
                              Subtype.mk.injEq] at hbranch
                            obtain ⟨rfl, rfl⟩ := hbranch
                            simp only [evalBounded,
                              Option.bind_eq_some_iff]
                            refine ⟨(.bool false,
                                ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                              ihEval cap m hm' c env hc d, ?_⟩
                            rw [ihEval cap b₁ (by omega) e env hb d]
                            simp
            | add a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        simp only [Prod.mk.injEq,
                          Subtype.mk.injEq] at hwr
                        obtain ⟨rfl, rfl⟩ := hwr
                        simp only [evalBounded, Option.bind_eq_some_iff]
                        exact ⟨(.int x,
                            ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval cap m hm' a env ha d,
                          (.int y,
                            ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval cap b₁ (by omega) b env hb d, by
                          simp [hw]⟩
            | sub a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        simp only [Prod.mk.injEq,
                          Subtype.mk.injEq] at hwr
                        obtain ⟨rfl, rfl⟩ := hwr
                        simp only [evalBounded, Option.bind_eq_some_iff]
                        exact ⟨(.int x,
                            ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval cap m hm' a env ha d,
                          (.int y,
                            ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval cap b₁ (by omega) b env hb d, by
                          simp [hw]⟩
            | mul a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.map_eq_some_iff] at hres
                        obtain ⟨w, hw, hwr⟩ := hres
                        simp only [Prod.mk.injEq,
                          Subtype.mk.injEq] at hwr
                        obtain ⟨rfl, rfl⟩ := hwr
                        simp only [evalBounded, Option.bind_eq_some_iff]
                        exact ⟨(.int x,
                            ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval cap m hm' a env ha d,
                          (.int y,
                            ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval cap b₁ (by omega) b env hb d, by
                          simp [hw]⟩
            | lt a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | int x =>
                    cases vb with
                    | int y =>
                        simp only [Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hres
                        obtain ⟨rfl, rfl⟩ := hres
                        simp only [evalBounded, Option.bind_eq_some_iff]
                        exact ⟨(.int x,
                            ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval cap m hm' a env ha d,
                          (.int y,
                            ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval cap b₁ (by omega) b env hb d, rfl⟩
            | eqNat a b =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, ha, a₂, hb, hres⟩ := h
                obtain ⟨va, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vb, ⟨b₂, hb₂⟩⟩ := a₂
                dsimp only at hb hb₂ hres
                cases va with
                | nat x =>
                    cases vb with
                    | nat y =>
                        simp only [Option.some.injEq, Prod.mk.injEq,
                          Subtype.mk.injEq] at hres
                        obtain ⟨rfl, rfl⟩ := hres
                        simp only [evalBounded, Option.bind_eq_some_iff]
                        exact ⟨(.nat x,
                            ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                          ihEval cap m hm' a env ha d,
                          (.nat y,
                            ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                          ihEval cap b₁ (by omega) b env hb d, rfl⟩
            | «repeat» count step init =>
                simp only [evalBounded, Option.bind_eq_some_iff] at h
                obtain ⟨a₁, hc, a₂, hs, a₃, hi, hloop⟩ := h
                obtain ⟨vc, ⟨b₁, hb₁⟩⟩ := a₁
                obtain ⟨vs, ⟨b₂, hb₂⟩⟩ := a₂
                obtain ⟨vi, ⟨b₃, hb₃⟩⟩ := a₃
                dsimp only at hs hi hloop hb₂ hb₃
                cases vc with
                | nat k =>
                    cases vs with
                    | closure env' body =>
                        cases hl : loopBounded cap body env' k b₃ vi with
                        | none => simp [hl] at hloop
                        | some x =>
                            obtain ⟨v', ⟨r', hr'⟩⟩ := x
                            simp only [hl, Option.map_some,
                              Option.some.injEq, Prod.mk.injEq,
                              Subtype.mk.injEq] at hloop
                            obtain ⟨rfl, rfl⟩ := hloop
                            simp only [evalBounded,
                              Option.bind_eq_some_iff]
                            refine ⟨(.nat k,
                                ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                              ihEval cap m hm' count env hc d,
                              (.closure env' body,
                                ⟨d + b₂, Nat.add_le_add_left hb₂ d⟩),
                              ihEval cap b₁ (by omega) step env hs d,
                              (vi,
                                ⟨d + b₃, Nat.add_le_add_left hb₃ d⟩),
                              ihEval cap b₂ (by omega) init env hi d,
                              ?_⟩
                            simp only [ihLoop cap b₃ (by omega) body
                                env' k hl d, Option.map_some]
      · intro cap m hm Γ τ body env k v w r hr h d
        cases k with
        | zero =>
            simp only [loopBounded, Option.map_eq_some_iff] at h
            obtain ⟨x, hx, hxr⟩ := h
            obtain ⟨rfl, -⟩ := checkMagnitude_some hx
            simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxr
            obtain ⟨rfl, rfl⟩ := hxr
            simp [loopBounded, hx]
        | succ k =>
            cases m with
            | zero => simp [loopBounded] at h
            | succ m =>
                have hm' : m ≤ n := by omega
                show loopBounded cap body env (k + 1) ((d + m) + 1) v =
                  some (w, ⟨d + r, by omega⟩)
                simp only [loopBounded, Option.bind_eq_some_iff] at h
                obtain ⟨x, hx, a₁, hbody, hloop⟩ := h
                obtain ⟨rfl, -⟩ := checkMagnitude_some hx
                obtain ⟨v', ⟨b₁, hb₁⟩⟩ := a₁
                dsimp only at hloop
                cases hl : loopBounded cap body env k b₁ v' with
                | none => simp [hl] at hloop
                | some x =>
                    obtain ⟨w', ⟨r', hr'⟩⟩ := x
                    simp only [hl, Option.map_some, Option.some.injEq,
                      Prod.mk.injEq, Subtype.mk.injEq] at hloop
                    obtain ⟨rfl, rfl⟩ := hloop
                    simp only [loopBounded, Option.bind_eq_some_iff]
                    refine ⟨_, hx, (v',
                        ⟨d + b₁, Nat.add_le_add_left hb₁ d⟩),
                      ihEval cap m hm' body _ hbody d, ?_⟩
                    rw [ihLoop cap b₁ (by omega) body env k hl d]
                    simp

/-- Budget monotonicity for the magnitude-capped evaluator:
granting `d` extra total-step budget at the same cap preserves
the value and adds exactly `d` to the remaining budget.  A gate
that raises the budget never revokes or changes a bounded result
it already produced. -/
theorem evalBounded_mono_offset {cap b : Nat} {Γ : List Ty}
    {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ) {v : Value τ}
    {r : Nat} {hr : r ≤ b}
    (h : evalBounded cap b e env = some (v, ⟨r, hr⟩)) (d : Nat) :
    evalBounded cap (d + b) e env = some (v, ⟨d + r, by omega⟩) :=
  (evalBounded_loopBounded_mono_offset b).1 cap b (Nat.le_refl b)
    e env h d

/-- Budget monotonicity, loop half. -/
theorem loopBounded_mono_offset {cap b : Nat} {Γ : List Ty}
    {τ : Ty} (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {v w : Value τ} {r : Nat} {hr : r ≤ b}
    (h : loopBounded cap body env k b v = some (w, ⟨r, hr⟩))
    (d : Nat) :
    loopBounded cap body env k (d + b) v =
      some (w, ⟨d + r, by omega⟩) :=
  (evalBounded_loopBounded_mono_offset b).2 cap b (Nat.le_refl b)
    body env k h d

/-- Bounded execution is monotone in both gate parameters:
raising the budget by `d` and the cap to any `cap' ≥ cap`
never revokes or changes a produced value. -/
theorem runClosedStepsBounded_mono {maxWeight budget cap cap' : Nat}
    (hcap : cap ≤ cap') {τ : Ty} {r : Raw} {v : Value τ}
    (h : runClosedStepsBounded maxWeight budget cap τ r = some v)
    (d : Nat) :
    runClosedStepsBounded maxWeight (d + budget) cap' τ r =
      some v := by
  obtain ⟨e, hc, ⟨rem, hr, hb⟩, -, -, -, -, -, -⟩ :=
    runClosedStepsBounded_some h
  have hb' := evalBounded_mono_offset e .nil
    (evalBounded_cap_mono hcap e .nil hb) d
  simp [runClosedStepsBounded, hc, hb']


end AxiomLang

#print axioms AxiomLang.checkedMul_eq_checkMagnitude
#print axioms AxiomLang.checkedAdd_eq_checkMagnitude
#print axioms AxiomLang.checkedSub_eq_checkMagnitude
#print axioms AxiomLang.checkMagnitude_some
#print axioms AxiomLang.evalBounded_to_evalSteps
#print axioms AxiomLang.loopBounded_to_loopSteps
#print axioms AxiomLang.evalBounded_cap_mono
#print axioms AxiomLang.loopBounded_cap_mono
#print axioms AxiomLang.evalBounded_magnitude_le
#print axioms AxiomLang.loopBounded_magnitude_le
#print axioms AxiomLang.evalSteps_to_evalBounded
#print axioms AxiomLang.loopSteps_to_loopBounded
#print axioms AxiomLang.runClosedStepsBounded_some
#print axioms AxiomLang.runClosedStepsBounded_int_some
#print axioms AxiomLang.runClosedStepsBounded_none_iff
#print axioms AxiomLang.hasType_runClosedStepsBounded_exists
#print axioms AxiomLang.evalBounded_mono_offset
#print axioms AxiomLang.loopBounded_mono_offset
#print axioms AxiomLang.runClosedStepsBounded_mono
