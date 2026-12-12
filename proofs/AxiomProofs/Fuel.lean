import AxiomLang.Fuel
import AxiomProofs.Entry

/-!
# Fuel-bounded evaluation: soundness and completeness

Main theorem `evalFuel_adequate_sound`: for every expression and
pointwise-related environments, (1) some fuel bound suffices for
`evalFuel` to succeed (at that bound and every larger one) with a
value related to the denotational result, and (2) every successful
fuel-bounded run, at any fuel, produces a value related to the
denotational result.  Together: fuel is a pure resource limit.  It
can refuse a program whose computed `repeat` count exceeds the
budget (which the written-literal weight bound cannot see), but it
can never change the answer, and granting more fuel eventually
always runs the program to its denotational result.

The proof is by induction on the expression, using the logical
relation `Value.Rel` at function type; the `repeat` case goes
through the loop lemmas below, inducting on the iteration count.
-/

namespace AxiomLang

/-- Variable lookup respects related environments. -/
theorem Var.lookupV_rel {Γ : List Ty} {τ : Ty} (x : Var Γ τ)
    {env : VEnv Γ} {envD : Env Γ} (h : VEnv.Rel env envD) :
    Value.Rel τ (x.lookupV env) (x.lookup envD) := by
  induction x with
  | zero =>
      cases h with
      | cons hv _ => exact hv
  | succ _ ih =>
      cases h with
      | cons _ henv => exact ih henv

/-- A loop whose iteration count exceeds the fuel budget is
refused, whatever the body would do: each iteration consumes one
unit of the fuel available to the rest.  This is the bound the
written-literal weight gate cannot give, because the count here
is a computed value, not a written literal. -/
theorem loopFuel_none_of_lt {Γ : List Ty} {τ : Ty}
    (body : Expr (τ :: Γ) τ) (env : VEnv Γ) :
    ∀ {k fuel : Nat} (v : Value τ), fuel < k →
      loopFuel body env k fuel v = none := by
  intro k
  induction k with
  | zero => intro fuel v h; omega
  | succ k ih =>
      intro fuel v h
      cases fuel with
      | zero => simp [loopFuel]
      | succ fuel =>
          cases he : evalFuel fuel body (.cons v env) with
          | none => simp [loopFuel, he]
          | some v' =>
              have : loopFuel body env k fuel v' = none :=
                ih v' (by omega)
              simp [loopFuel, he, this]

/-- Loop completeness: if the step closure is related to `f`
(both halves of `Value.Rel` at arrow type, stated directly),
then for every iteration count some fuel bound suffices to run
the loop to a value related to `iterate k f x`. -/
theorem loopFuel_adequate {Γ : List Ty} {τ : Ty}
    {body : Expr (τ :: Γ) τ} {env : VEnv Γ} {f : τ.denote → τ.denote}
    (hstep : ∀ (va : Value τ) (x : τ.denote), Value.Rel τ va x →
      (∀ (fuel : Nat) (v : Value τ),
        evalFuel fuel body (.cons va env) = some v →
        Value.Rel τ v (f x)) ∧
      (∃ (fuel : Nat) (v : Value τ),
        (∀ m : Nat, fuel ≤ m →
          evalFuel m body (.cons va env) = some v) ∧
        Value.Rel τ v (f x))) :
    ∀ (k : Nat) {v : Value τ} {x : τ.denote}, Value.Rel τ v x →
      ∃ (fuel : Nat) (w : Value τ),
        (∀ m : Nat, fuel ≤ m → loopFuel body env k m v = some w) ∧
        Value.Rel τ w (iterate k f x) := by
  intro k
  induction k with
  | zero =>
      intro v x hv
      exact ⟨0, v, fun m _ => by cases m <;> simp [loopFuel], hv⟩
  | succ k ih =>
      intro v x hv
      obtain ⟨n₁, w₁, hw₁, hrel₁⟩ := (hstep v x hv).2
      obtain ⟨n₂, w, hw, hrel⟩ := ih hrel₁
      refine ⟨max n₁ n₂ + 1, w, ?_, hrel⟩
      intro m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [loopFuel, hw₁ m' (by omega), hw m' (by omega)]

/-- Loop soundness: any successful fuel-bounded loop run produces
a value related to the denotational iteration. -/
theorem loopFuel_sound {Γ : List Ty} {τ : Ty}
    {body : Expr (τ :: Γ) τ} {env : VEnv Γ} {f : τ.denote → τ.denote}
    (hstep : ∀ (va : Value τ) (x : τ.denote), Value.Rel τ va x →
      (∀ (fuel : Nat) (v : Value τ),
        evalFuel fuel body (.cons va env) = some v →
        Value.Rel τ v (f x)) ∧
      (∃ (fuel : Nat) (v : Value τ),
        (∀ m : Nat, fuel ≤ m →
          evalFuel m body (.cons va env) = some v) ∧
        Value.Rel τ v (f x))) :
    ∀ {k fuel : Nat} {v : Value τ} {x : τ.denote} {w : Value τ},
      Value.Rel τ v x → loopFuel body env k fuel v = some w →
      Value.Rel τ w (iterate k f x) := by
  intro k
  induction k with
  | zero =>
      intro fuel v x w hv h
      simp [loopFuel] at h
      subst h
      exact hv
  | succ k ih =>
      intro fuel v x w hv h
      cases fuel with
      | zero => simp [loopFuel] at h
      | succ fuel =>
          cases he : evalFuel fuel body (.cons v env) with
          | none => simp [loopFuel, he] at h
          | some v' =>
              have hloop : loopFuel body env k fuel v' = some w := by
                simpa [loopFuel, he] using h
              exact ih ((hstep v x hv).1 fuel v' he) hloop

/-- Main theorem: fuel-bounded evaluation is sound and complete
w.r.t. the denotational semantics, for every expression and
pointwise-related environments.

1. Completeness: some fuel bound suffices, and every larger
   bound also succeeds with the same value, related to
   `e.eval envD`.
2. Soundness: every successful run at any fuel produces a value
   related to `e.eval envD`.

So a fuel refusal means the budget was exceeded, never that the
program means something else; and no program is refused at every
budget. -/
theorem evalFuel_adequate_sound {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {env : VEnv Γ} {envD : Env Γ}, VEnv.Rel env envD →
      (∃ (fuel : Nat) (v : Value τ),
        (∀ m : Nat, fuel ≤ m → evalFuel m e env = some v) ∧
        Value.Rel τ v (e.eval envD)) ∧
      (∀ (fuel : Nat) (v : Value τ),
        evalFuel fuel e env = some v → Value.Rel τ v (e.eval envD)) := by
  induction e with
  | litNat n =>
      intro env envD _
      constructor
      · refine ⟨1, .nat n, ?_, rfl⟩
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp [evalFuel]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            simp [evalFuel] at h
            subst h
            rfl
  | litInt n =>
      intro env envD _
      constructor
      · refine ⟨1, .int n, ?_, rfl⟩
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp [evalFuel]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            simp [evalFuel] at h
            subst h
            rfl
  | litBool b =>
      intro env envD _
      constructor
      · refine ⟨1, .bool b, ?_, rfl⟩
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp [evalFuel]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            simp [evalFuel] at h
            subst h
            rfl
  | var x =>
      intro env envD henv
      constructor
      · refine ⟨1, x.lookupV env, ?_, x.lookupV_rel henv⟩
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp [evalFuel]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            simp [evalFuel] at h
            subst h
            exact x.lookupV_rel henv
  | lam body ih =>
      intro env envD henv
      have hrel : Value.Rel _ (.closure env body)
          ((Expr.lam body).eval envD) := by
        intro va x hva
        constructor
        · intro fuel v h
          exact (ih (.cons hva henv)).2 fuel v h
        · exact (ih (.cons hva henv)).1
      constructor
      · refine ⟨1, .closure env body, ?_, hrel⟩
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp [evalFuel]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            simp [evalFuel] at h
            subst h
            exact hrel
  | app f a ihf iha =>
      intro env envD henv
      constructor
      · obtain ⟨nf, vf, hf, hrelf⟩ := (ihf henv).1
        obtain ⟨na, va, ha, hrela⟩ := (iha henv).1
        cases vf with
        | closure env' body =>
            obtain ⟨nbody, v, hv, hrelv⟩ :=
              (hrelf va (a.eval envD) hrela).2
            refine ⟨max (max nf na) nbody + 1, v, ?_, hrelv⟩
            intro m hm
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            simp [evalFuel, hf m' (by omega), ha m' (by omega),
              hv m' (by omega)]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases hf : evalFuel fuel f env with
            | none => simp [evalFuel, hf] at h
            | some vf =>
                cases ha : evalFuel fuel a env with
                | none => simp [evalFuel, hf, ha] at h
                | some va =>
                    cases vf with
                    | closure env' body =>
                        have hbody :
                            evalFuel fuel body (.cons va env') =
                              some v := by
                          simpa [evalFuel, hf, ha] using h
                        exact (((ihf henv).2 fuel _ hf) va
                          (a.eval envD) ((iha henv).2 fuel _ ha)).1
                          fuel v hbody
  | ite c t e ihc iht ihe =>
      intro env envD henv
      constructor
      · obtain ⟨nc, vc, hc, hrelc⟩ := (ihc henv).1
        cases vc with
        | bool b =>
            have hcb : c.eval envD = b := hrelc
            cases b with
            | true =>
                obtain ⟨nt, vt, ht, hrelt⟩ := (iht henv).1
                refine ⟨max nc nt + 1, vt, ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, hc m' (by omega), ht m' (by omega)]
                · show Value.Rel _ vt
                    (match c.eval envD with
                      | true => t.eval envD | false => e.eval envD)
                  rw [hcb]
                  exact hrelt
            | false =>
                obtain ⟨ne, ve, he, hrele⟩ := (ihe henv).1
                refine ⟨max nc ne + 1, ve, ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, hc m' (by omega), he m' (by omega)]
                · show Value.Rel _ ve
                    (match c.eval envD with
                      | true => t.eval envD | false => e.eval envD)
                  rw [hcb]
                  exact hrele
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases hc : evalFuel fuel c env with
            | none => simp [evalFuel, hc] at h
            | some vc =>
                cases vc with
                | bool b =>
                    have hcb : c.eval envD = b :=
                      (ihc henv).2 fuel _ hc
                    cases b with
                    | true =>
                        have ht : evalFuel fuel t env = some v := by
                          simpa [evalFuel, hc] using h
                        show Value.Rel _ v
                          (match c.eval envD with
                            | true => t.eval envD
                            | false => e.eval envD)
                        rw [hcb]
                        exact (iht henv).2 fuel v ht
                    | false =>
                        have he : evalFuel fuel e env = some v := by
                          simpa [evalFuel, hc] using h
                        show Value.Rel _ v
                          (match c.eval envD with
                            | true => t.eval envD
                            | false => e.eval envD)
                        rw [hcb]
                        exact (ihe henv).2 fuel v he
  | add a b iha ihb =>
      intro env envD henv
      constructor
      · obtain ⟨na, va, ha, hrela⟩ := (iha henv).1
        obtain ⟨nb, vb, hb, hrelb⟩ := (ihb henv).1
        cases va with
        | int x =>
            cases vb with
            | int y =>
                have hax : a.eval envD = x := hrela
                have hby : b.eval envD = y := hrelb
                refine ⟨max na nb + 1, .int (x + y), ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, ha m' (by omega), hb m' (by omega)]
                · show (a.eval envD + b.eval envD) = x + y
                  rw [hax, hby]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases ha : evalFuel fuel a env with
            | none => simp [evalFuel, ha] at h
            | some va =>
                cases hb : evalFuel fuel b env with
                | none => simp [evalFuel, ha, hb] at h
                | some vb =>
                    cases va with
                    | int x =>
                        cases vb with
                        | int y =>
                            simp [evalFuel, ha, hb] at h
                            subst h
                            have hax : a.eval envD = x :=
                              (iha henv).2 fuel _ ha
                            have hby : b.eval envD = y :=
                              (ihb henv).2 fuel _ hb
                            show (a.eval envD + b.eval envD) = x + y
                            rw [hax, hby]
  | sub a b iha ihb =>
      intro env envD henv
      constructor
      · obtain ⟨na, va, ha, hrela⟩ := (iha henv).1
        obtain ⟨nb, vb, hb, hrelb⟩ := (ihb henv).1
        cases va with
        | int x =>
            cases vb with
            | int y =>
                have hax : a.eval envD = x := hrela
                have hby : b.eval envD = y := hrelb
                refine ⟨max na nb + 1, .int (x - y), ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, ha m' (by omega), hb m' (by omega)]
                · show (a.eval envD - b.eval envD) = x - y
                  rw [hax, hby]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases ha : evalFuel fuel a env with
            | none => simp [evalFuel, ha] at h
            | some va =>
                cases hb : evalFuel fuel b env with
                | none => simp [evalFuel, ha, hb] at h
                | some vb =>
                    cases va with
                    | int x =>
                        cases vb with
                        | int y =>
                            simp [evalFuel, ha, hb] at h
                            subst h
                            have hax : a.eval envD = x :=
                              (iha henv).2 fuel _ ha
                            have hby : b.eval envD = y :=
                              (ihb henv).2 fuel _ hb
                            show (a.eval envD - b.eval envD) = x - y
                            rw [hax, hby]
  | mul a b iha ihb =>
      intro env envD henv
      constructor
      · obtain ⟨na, va, ha, hrela⟩ := (iha henv).1
        obtain ⟨nb, vb, hb, hrelb⟩ := (ihb henv).1
        cases va with
        | int x =>
            cases vb with
            | int y =>
                have hax : a.eval envD = x := hrela
                have hby : b.eval envD = y := hrelb
                refine ⟨max na nb + 1, .int (x * y), ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, ha m' (by omega), hb m' (by omega)]
                · show (a.eval envD * b.eval envD) = x * y
                  rw [hax, hby]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases ha : evalFuel fuel a env with
            | none => simp [evalFuel, ha] at h
            | some va =>
                cases hb : evalFuel fuel b env with
                | none => simp [evalFuel, ha, hb] at h
                | some vb =>
                    cases va with
                    | int x =>
                        cases vb with
                        | int y =>
                            simp [evalFuel, ha, hb] at h
                            subst h
                            have hax : a.eval envD = x :=
                              (iha henv).2 fuel _ ha
                            have hby : b.eval envD = y :=
                              (ihb henv).2 fuel _ hb
                            show (a.eval envD * b.eval envD) = x * y
                            rw [hax, hby]
  | lt a b iha ihb =>
      intro env envD henv
      constructor
      · obtain ⟨na, va, ha, hrela⟩ := (iha henv).1
        obtain ⟨nb, vb, hb, hrelb⟩ := (ihb henv).1
        cases va with
        | int x =>
            cases vb with
            | int y =>
                have hax : a.eval envD = x := hrela
                have hby : b.eval envD = y := hrelb
                refine ⟨max na nb + 1, .bool (decide (x < y)), ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, ha m' (by omega), hb m' (by omega)]
                · show decide (a.eval envD < b.eval envD) =
                    decide (x < y)
                  rw [hax, hby]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases ha : evalFuel fuel a env with
            | none => simp [evalFuel, ha] at h
            | some va =>
                cases hb : evalFuel fuel b env with
                | none => simp [evalFuel, ha, hb] at h
                | some vb =>
                    cases va with
                    | int x =>
                        cases vb with
                        | int y =>
                            simp [evalFuel, ha, hb] at h
                            subst h
                            have hax : a.eval envD = x :=
                              (iha henv).2 fuel _ ha
                            have hby : b.eval envD = y :=
                              (ihb henv).2 fuel _ hb
                            show decide (a.eval envD < b.eval envD) =
                              decide (x < y)
                            rw [hax, hby]
  | eqNat a b iha ihb =>
      intro env envD henv
      constructor
      · obtain ⟨na, va, ha, hrela⟩ := (iha henv).1
        obtain ⟨nb, vb, hb, hrelb⟩ := (ihb henv).1
        cases va with
        | nat x =>
            cases vb with
            | nat y =>
                have hax : a.eval envD = x := hrela
                have hby : b.eval envD = y := hrelb
                refine ⟨max na nb + 1, .bool (decide (x = y)), ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, ha m' (by omega), hb m' (by omega)]
                · show decide (a.eval envD = b.eval envD) =
                    decide (x = y)
                  rw [hax, hby]
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases ha : evalFuel fuel a env with
            | none => simp [evalFuel, ha] at h
            | some va =>
                cases hb : evalFuel fuel b env with
                | none => simp [evalFuel, ha, hb] at h
                | some vb =>
                    cases va with
                    | nat x =>
                        cases vb with
                        | nat y =>
                            simp [evalFuel, ha, hb] at h
                            subst h
                            have hax : a.eval envD = x :=
                              (iha henv).2 fuel _ ha
                            have hby : b.eval envD = y :=
                              (ihb henv).2 fuel _ hb
                            show decide (a.eval envD = b.eval envD) =
                              decide (x = y)
                            rw [hax, hby]
  | «repeat» count step init ihc ihs ihi =>
      intro env envD henv
      constructor
      · obtain ⟨nc, vc, hc, hrelc⟩ := (ihc henv).1
        obtain ⟨ns, vs, hs, hrels⟩ := (ihs henv).1
        obtain ⟨ni, vi, hi, hreli⟩ := (ihi henv).1
        cases vc with
        | nat k =>
            cases vs with
            | closure env' body =>
                have hck : count.eval envD = k := hrelc
                obtain ⟨nloop, w, hw, hrelw⟩ :=
                  loopFuel_adequate hrels k hreli
                refine ⟨max (max (max nc ns) ni) nloop + 1, w, ?_, ?_⟩
                · intro m hm
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
                    ⟨m - 1, by omega⟩
                  simp [evalFuel, hc m' (by omega), hs m' (by omega),
                    hi m' (by omega), hw m' (by omega)]
                · show Value.Rel _ w
                    (iterate (count.eval envD) (step.eval envD)
                      (init.eval envD))
                  rw [hck]
                  exact hrelw
      · intro fuel v h
        cases fuel with
        | zero => simp [evalFuel] at h
        | succ fuel =>
            cases hc : evalFuel fuel count env with
            | none => simp [evalFuel, hc] at h
            | some vc =>
                cases hs : evalFuel fuel step env with
                | none => simp [evalFuel, hc, hs] at h
                | some vs =>
                    cases hi : evalFuel fuel init env with
                    | none => simp [evalFuel, hc, hs, hi] at h
                    | some vi =>
                        cases vc with
                        | nat k =>
                            cases vs with
                            | closure env' body =>
                                have hloop :
                                    loopFuel body env' k fuel vi =
                                      some v := by
                                  simpa [evalFuel, hc, hs, hi] using h
                                have hck : count.eval envD = k :=
                                  (ihc henv).2 fuel _ hc
                                show Value.Rel _ v
                                  (iterate (count.eval envD)
                                    (step.eval envD) (init.eval envD))
                                rw [hck]
                                exact loopFuel_sound
                                  ((ihs henv).2 fuel _ hs)
                                  ((ihi henv).2 fuel _ hi) hloop

/-- Soundness alone: a successful fuel-bounded run never changes
the answer. -/
theorem evalFuel_sound {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {env : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel env envD)
    {fuel : Nat} {v : Value τ} (h : evalFuel fuel e env = some v) :
    Value.Rel τ v (e.eval envD) :=
  (evalFuel_adequate_sound e henv).2 fuel v h

/-- Completeness alone: every expression runs to a related value
once the fuel budget is large enough, and keeps succeeding at
every larger budget with the same value. -/
theorem evalFuel_exists_fuel {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    {env : VEnv Γ} {envD : Env Γ} (henv : VEnv.Rel env envD) :
    ∃ (fuel : Nat) (v : Value τ),
      (∀ m : Nat, fuel ≤ m → evalFuel m e env = some v) ∧
      Value.Rel τ v (e.eval envD) :=
  (evalFuel_adequate_sound e henv).1

/-- At base types the relation is equality: a related natural
value is exactly the denotational natural. -/
theorem Value.Rel.nat_eq {v : Value .nat} {x : Nat}
    (h : Value.Rel .nat v x) : ∃ n, v = .nat n ∧ x = n := by
  cases v with
  | nat n => exact ⟨n, rfl, h⟩

/-- At base types the relation is equality (integers). -/
theorem Value.Rel.int_eq {v : Value .int} {x : Int}
    (h : Value.Rel .int v x) : ∃ n, v = .int n ∧ x = n := by
  cases v with
  | int n => exact ⟨n, rfl, h⟩

/-- At base types the relation is equality (booleans). -/
theorem Value.Rel.bool_eq {v : Value .bool} {x : Bool}
    (h : Value.Rel .bool v x) : ∃ b, v = .bool b ∧ x = b := by
  cases v with
  | bool b => exact ⟨b, rfl, h⟩

/-- Fuel-bounded execution, soundness: a produced value means the
weighted gate accepted (typing, weight and written-literal
bounds, fidelity) and the value is related to the accepted
program's denotational result.  No gate-rejected program runs,
and no run produces a different answer than `Expr.eval`. -/
theorem runClosedFuel_some {maxWeight fuel : Nat} {τ : Ty} {r : Raw}
    {v : Value τ} (h : runClosedFuel maxWeight fuel τ r = some v) :
    ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
      evalFuel fuel e .nil = some v ∧
      Value.Rel τ v (e.eval .nil) ∧ e.erase = r ∧
      HasType [] r τ ∧ r.weight ≤ maxWeight ∧
      r.maxNatLit ≤ maxWeight := by
  unfold runClosedFuel at h
  cases hc : checkClosedWeighted maxWeight τ r with
  | none => simp [hc] at h
  | some e =>
      simp [hc] at h
      obtain ⟨htype, hw, herase, _, hmax⟩ :=
        checkClosedWeighted_some hc
      exact ⟨e, rfl, h, evalFuel_sound e .nil h, herase, htype, hw,
        hmax⟩

/-- Fuel-bounded execution at integer type is exact: the produced
value is the very integer the unbounded weighted entry point
produces. -/
theorem runClosedFuel_int_some {maxWeight fuel : Nat} {r : Raw}
    {v : Value .int}
    (h : runClosedFuel maxWeight fuel .int r = some v) :
    ∃ n : Int, v = .int n ∧
      runClosedWeighted maxWeight .int r = some n := by
  obtain ⟨e, hc, _, hrel, _, _, _, _⟩ := runClosedFuel_some h
  obtain ⟨n, hv, hn⟩ := hrel.int_eq
  exact ⟨n, hv, by simp [runClosedWeighted, hc, hn]⟩

/-- Fuel-bounded execution, completeness: every closed program of
type `τ` within the weight bound runs under some fuel budget, and
under every larger budget, to a value related to its denotational
result.  Fuel refusal is therefore always a budget statement,
never a semantic one. -/
theorem hasType_runClosedFuel_exists {maxWeight : Nat} {τ : Ty}
    {r : Raw} (htype : HasType [] r τ) (hw : r.weight ≤ maxWeight) :
    ∃ (fuel : Nat) (v : Value τ),
      (∀ m : Nat, fuel ≤ m →
        runClosedFuel maxWeight m τ r = some v) ∧
      ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
        Value.Rel τ v (e.eval .nil) ∧ e.erase = r := by
  obtain ⟨e, he⟩ := hasType_checkClosedWeighted htype hw
  obtain ⟨fuel, v, hv, hrel⟩ := evalFuel_exists_fuel e .nil
  obtain ⟨_, _, herase, _, _⟩ := checkClosedWeighted_some he
  refine ⟨fuel, v, ?_, e, he, hrel, herase⟩
  intro m hm
  simp [runClosedFuel, he, hv m hm]

/-- Fuel-bounded refusal is exactly gate rejection or fuel
exhaustion of the accepted program; there is no third cause. -/
theorem runClosedFuel_none_iff {maxWeight fuel : Nat} {τ : Ty}
    {r : Raw} :
    runClosedFuel maxWeight fuel τ r = none ↔
      checkClosedWeighted maxWeight τ r = none ∨
      ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
        evalFuel fuel e .nil = none := by
  unfold runClosedFuel
  cases hc : checkClosedWeighted maxWeight τ r with
  | none => simp
  | some e => simp

end AxiomLang

#print axioms AxiomLang.loopFuel_none_of_lt
#print axioms AxiomLang.evalFuel_adequate_sound
#print axioms AxiomLang.evalFuel_sound
#print axioms AxiomLang.evalFuel_exists_fuel
#print axioms AxiomLang.runClosedFuel_some
#print axioms AxiomLang.runClosedFuel_int_some
#print axioms AxiomLang.hasType_runClosedFuel_exists
#print axioms AxiomLang.runClosedFuel_none_iff
