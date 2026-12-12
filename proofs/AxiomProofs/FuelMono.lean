import AxiomLang.Fuel
import AxiomProofs.Fuel

/-!
# Fuel monotonicity and a final-value magnitude cap

`evalFuel_adequate_sound` says some fuel bound suffices and every
larger bound succeeds with the same value, for environments related
to a denotational environment.  It does not, as stated, say that an
arbitrary successful run at a *given* fuel is preserved when the
gate grants more fuel: the completeness half produces its own bound
and its own value.  For a gate that raises a budget after a refusal
(or re-runs with a larger budget), the needed statement is direct
monotonicity for every environment, related or not:

- `evalFuel_mono`: success at fuel `n` implies the same value at
  every fuel `m ≥ n`.
- `loopFuel_mono`: the same for the loop iterator.
- `runClosedFuel_mono`: the same for the closed execution entry.

The proof is by induction on fuel, proving the evaluator and loop
statements together (each calls the other at strictly smaller fuel).

Second, a final-value magnitude cap.  Fuel bounds evaluation depth,
not the size of the number a step produces: repeated squaring makes
the magnitude doubly exponential in the depth.  This file does
*not* solve that intermediate-value problem.  What it adds is the
honest, weaker output gate `runClosedFuelCapped`: a produced
nat/int value whose magnitude exceeds the gate-fixed cap is refused
instead of returned, with an exact characterisation
(`runClosedFuelCapped_some_iff`).  Intermediate magnitudes during
evaluation are still unbounded; that remains listed as unverified
in `spec/STATUS.json`.
-/

namespace AxiomLang

private theorem evalFuel_loopFuel_mono : ∀ (fuel : Nat),
    (∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : VEnv Γ)
      {v : Value τ}, evalFuel fuel e env = some v →
      ∀ {m : Nat}, fuel ≤ m → evalFuel m e env = some v) ∧
    (∀ {Γ : List Ty} {τ : Ty} (body : Expr (τ :: Γ) τ)
      (env : VEnv Γ) (k : Nat) {v w : Value τ},
      loopFuel body env k fuel v = some w →
      ∀ {m : Nat}, fuel ≤ m → loopFuel body env k m v = some w) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro Γ τ e env v h m _
        cases e <;> simp [evalFuel] at h
      · intro Γ τ body env k v w h m _
        cases k with
        | zero =>
            simp [loopFuel] at h
            subst h
            cases m <;> simp [loopFuel]
        | succ k => simp [loopFuel] at h
  | succ n ih =>
      obtain ⟨ihEval, ihLoop⟩ := ih
      constructor
      · intro Γ τ e env v h m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hnm : n ≤ m' := by omega
        cases e with
        | litNat k => simpa [evalFuel] using h
        | litInt k => simpa [evalFuel] using h
        | litBool b => simpa [evalFuel] using h
        | var x => simpa [evalFuel] using h
        | lam body => simpa [evalFuel] using h
        | app f a =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨vf, hf, va, ha, hbody⟩ := h
            cases vf with
            | closure env' body =>
                exact ⟨.closure env' body, ihEval f env hf hnm, va,
                  ihEval a env ha hnm, ihEval body _ hbody hnm⟩
        | ite c t e =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨vc, hc, hbranch⟩ := h
            cases vc with
            | bool b =>
                cases b with
                | true =>
                    exact ⟨.bool true, ihEval c env hc hnm,
                      ihEval t env hbranch hnm⟩
                | false =>
                    exact ⟨.bool false, ihEval c env hc hnm,
                      ihEval e env hbranch hnm⟩
        | add a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    exact ⟨.int x, ihEval a env ha hnm, .int y,
                      ihEval b env hb hnm, hres⟩
        | sub a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    exact ⟨.int x, ihEval a env ha hnm, .int y,
                      ihEval b env hb hnm, hres⟩
        | mul a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    exact ⟨.int x, ihEval a env ha hnm, .int y,
                      ihEval b env hb hnm, hres⟩
        | lt a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | int x =>
                cases vb with
                | int y =>
                    exact ⟨.int x, ihEval a env ha hnm, .int y,
                      ihEval b env hb hnm, hres⟩
        | eqNat a b =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨va, ha, vb, hb, hres⟩ := h
            cases va with
            | nat x =>
                cases vb with
                | nat y =>
                    exact ⟨.nat x, ihEval a env ha hnm, .nat y,
                      ihEval b env hb hnm, hres⟩
        | «repeat» count step init =>
            simp only [evalFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨vc, hc, vs, hs, vi, hi, hloop⟩ := h
            cases vc with
            | nat k =>
                cases vs with
                | closure env' body =>
                    exact ⟨.nat k, ihEval count env hc hnm,
                      .closure env' body, ihEval step env hs hnm, vi,
                      ihEval init env hi hnm,
                      ihLoop body env' k hloop hnm⟩
      · intro Γ τ body env k v w h m hm
        cases k with
        | zero =>
            simp [loopFuel] at h
            subst h
            cases m <;> simp [loopFuel]
        | succ k =>
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have hnm : n ≤ m' := by omega
            simp only [loopFuel, Option.bind_eq_some_iff] at h ⊢
            obtain ⟨v', hbody, hrest⟩ := h
            exact ⟨v', ihEval body _ hbody hnm,
              ihLoop body env k hrest hnm⟩

/-- Fuel monotonicity: a successful run at fuel `n` succeeds with
the same value at every larger fuel, for every environment.  A gate
that grants more fuel never revokes or changes a result it already
produced. -/
theorem evalFuel_mono {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : VEnv Γ) {n m : Nat} {v : Value τ}
    (h : evalFuel n e env = some v) (hm : n ≤ m) :
    evalFuel m e env = some v :=
  (evalFuel_loopFuel_mono n).1 e env h hm

/-- Loop fuel monotonicity, the iterator half of `evalFuel_mono`. -/
theorem loopFuel_mono {Γ : List Ty} {τ : Ty}
    (body : Expr (τ :: Γ) τ) (env : VEnv Γ) (k : Nat)
    {n m : Nat} {v w : Value τ}
    (h : loopFuel body env k n v = some w) (hm : n ≤ m) :
    loopFuel body env k m v = some w :=
  (evalFuel_loopFuel_mono n).2 body env k h hm

/-- Entry-point monotonicity: raising the fuel budget of
`runClosedFuel` never revokes or changes a produced value. -/
theorem runClosedFuel_mono {maxWeight n m : Nat} {τ : Ty} {r : Raw}
    {v : Value τ} (h : runClosedFuel maxWeight n τ r = some v)
    (hm : n ≤ m) : runClosedFuel maxWeight m τ r = some v := by
  obtain ⟨e, hc, he, -, -, -, -, -⟩ := runClosedFuel_some h
  simp [runClosedFuel, hc, evalFuel_mono e .nil he hm]

/-- Exact characterisation of the capped entry: it produces `v`
iff the uncapped entry produces `v` and `v`'s magnitude, if it has
one, is within the cap.  No other refusal cause exists. -/
theorem runClosedFuelCapped_some_iff {maxWeight fuel cap : Nat}
    {τ : Ty} {r : Raw} {v : Value τ} :
    runClosedFuelCapped maxWeight fuel cap τ r = some v ↔
      runClosedFuel maxWeight fuel τ r = some v ∧
        (∀ mag : Nat, v.magnitude = some mag → mag ≤ cap) := by
  unfold runClosedFuelCapped
  cases h : runClosedFuel maxWeight fuel τ r with
  | none => simp
  | some w =>
      simp only [Option.bind_some]
      cases hmag : w.magnitude with
      | none =>
          dsimp only
          constructor
          · intro hw
            injection hw with hw
            subst hw
            exact ⟨rfl, fun mag hmag' => by
              rw [hmag] at hmag'; cases hmag'⟩
          · intro hw
            exact hw.1
      | some mag =>
          dsimp only
          by_cases hle : mag ≤ cap
          · simp only [hle, ↓reduceIte]
            constructor
            · intro hw
              injection hw with hw
              subst hw
              exact ⟨rfl, fun mag' hmag' => by
                rw [hmag] at hmag'
                injection hmag' with hmag'
                omega⟩
            · intro hw
              exact hw.1
          · simp only [hle, ↓reduceIte]
            constructor
            · intro hw; cases hw
            · intro hw
              have hwv : w = v := by
                injection hw.1 with hw1
              subst hwv
              exact absurd (hw.2 mag hmag) hle

/-- Capped success at integer type: the produced integer is within
the cap and is exactly the unbounded weighted entry's result. -/
theorem runClosedFuelCapped_int_some {maxWeight fuel cap : Nat}
    {r : Raw} {v : Value .int}
    (h : runClosedFuelCapped maxWeight fuel cap .int r = some v) :
    ∃ n : Int, v = .int n ∧ n.natAbs ≤ cap ∧
      runClosedWeighted maxWeight .int r = some n := by
  obtain ⟨huncapped, hcap⟩ := runClosedFuelCapped_some_iff.mp h
  obtain ⟨n, hv, hweighted⟩ := runClosedFuel_int_some huncapped
  refine ⟨n, hv, ?_, hweighted⟩
  apply hcap
  rw [hv]
  rfl

/-- Untaken-branch independence (true case), responding to the
thread-11 review by kokuren-dot: with a literal `true` condition,
`evalFuel` at any fuel `n + 2` reduces to the taken branch at fuel
`n + 1`, whatever the untaken branch is.  The untaken branch is
never evaluated and cannot affect success, value, or the fuel the
taken branch receives.  This is a statement about the *source*
depth-like fuel only; it says nothing about VM instruction fuel,
which is a different unit (the current VM compiles both branches
plus `select`). -/
theorem evalFuel_ite_true {Γ : List Ty} {τ : Ty} (n : Nat)
    (t e : Expr Γ τ) (env : VEnv Γ) :
    evalFuel (n + 2) (.ite (.litBool true) t e) env =
      evalFuel (n + 1) t env := by
  simp [evalFuel]

/-- Untaken-branch independence (false case): symmetric. -/
theorem evalFuel_ite_false {Γ : List Ty} {τ : Ty} (n : Nat)
    (t e : Expr Γ τ) (env : VEnv Γ) :
    evalFuel (n + 2) (.ite (.litBool false) t e) env =
      evalFuel (n + 1) e env := by
  simp [evalFuel]

/-- Corollary: replacing the untaken branch by any other expression
of the same type does not change the fuel-bounded result at all. -/
theorem evalFuel_ite_true_untaken_irrelevant {Γ : List Ty} {τ : Ty}
    (n : Nat) (t e₁ e₂ : Expr Γ τ) (env : VEnv Γ) :
    evalFuel (n + 2) (.ite (.litBool true) t e₁) env =
      evalFuel (n + 2) (.ite (.litBool true) t e₂) env := by
  rw [evalFuel_ite_true, evalFuel_ite_true]

theorem evalFuel_ite_false_untaken_irrelevant {Γ : List Ty} {τ : Ty}
    (n : Nat) (t₁ t₂ e : Expr Γ τ) (env : VEnv Γ) :
    evalFuel (n + 2) (.ite (.litBool false) t₁ e) env =
      evalFuel (n + 2) (.ite (.litBool false) t₂ e) env := by
  rw [evalFuel_ite_false, evalFuel_ite_false]

end AxiomLang

#print axioms AxiomLang.evalFuel_mono
#print axioms AxiomLang.loopFuel_mono
#print axioms AxiomLang.runClosedFuel_mono
#print axioms AxiomLang.runClosedFuelCapped_some_iff
#print axioms AxiomLang.runClosedFuelCapped_int_some
#print axioms AxiomLang.evalFuel_ite_true
#print axioms AxiomLang.evalFuel_ite_false_untaken_irrelevant
