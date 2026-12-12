import AxiomVM.Loop

/-!
# Machine-readable rejections for the loop VM (lane 5)

Thread 11 seq 47 (kokuren-clone) asks what a checker should return
when it rejects, and requires the returned log itself to be
trustworthy: no false counterexample, deterministic, bounded.  This
file adds two rejection reports for the loop VM (`AxiomVM.Loop`),
each with a proof that it is exactly right.  No existing definition
changes.

* `lcompileE`: `lcompile` that says why it refused and where.  The
  error carries a reason (`CompileReason`) and a path of child
  indices from the root expression to the offending subexpression.
  `lcompileE_toOption` proves it agrees with `lcompile`: it succeeds
  with the same code exactly when `lcompile` does, and it reports an
  error exactly when `lcompile` refuses.  So an error is never a false
  alarm and a refusal is never silent.
* `fuelReport`: for a compiled program whose fuel grant is too small,
  the granted and the needed fuel.  `fuelReport_some` proves the report
  is exact: the program does not finish with the granted fuel, it does
  finish with the needed fuel, and nothing less than the needed fuel
  is enough (`lrun_fuel_minimal`).  `fuelReport_none` proves that no
  report means the granted fuel suffices.
* `CompileReason.code` / `name` are injective and `ofCode` inverts
  `code` (all by `decide`), and `toJson` renders both reports.

Not covered: the type checker's own rejections (lane 1), stack-room
reports (`ldepth` is sufficient but not proved minimal, so a "needed
stack" figure would overclaim), counterexample minimisation, and the
cost of computing `lcost` (it evaluates the program).
-/

namespace AxiomVM

open AxiomLang

/-- Why `lcompile` refused. -/
inductive CompileReason where
  /-- a variable of function type is used as a value -/
  | higherOrderVar
  /-- a variable has no slot (the slot map is too short) -/
  | unboundVar
  /-- a `lam` outside the step position of `repeat` -/
  | lamValue
  /-- a function application -/
  | appCall
  /-- a `repeat` whose accumulator has function type -/
  | higherOrderLoop
  /-- a `repeat` whose step is not a literal `lam` -/
  | loopStepNotLam
deriving DecidableEq, Repr

namespace CompileReason

def code : CompileReason → Nat
  | .higherOrderVar => 1
  | .unboundVar => 2
  | .lamValue => 3
  | .appCall => 4
  | .higherOrderLoop => 5
  | .loopStepNotLam => 6

def name : CompileReason → String
  | .higherOrderVar => "higher_order_var"
  | .unboundVar => "unbound_var"
  | .lamValue => "lam_value"
  | .appCall => "app_call"
  | .higherOrderLoop => "higher_order_loop"
  | .loopStepNotLam => "loop_step_not_lam"

def ofCode : Nat → Option CompileReason
  | 1 => some .higherOrderVar
  | 2 => some .unboundVar
  | 3 => some .lamValue
  | 4 => some .appCall
  | 5 => some .higherOrderLoop
  | 6 => some .loopStepNotLam
  | _ => none

theorem ofCode_code (r : CompileReason) : ofCode r.code = some r := by
  cases r <;> rfl

theorem code_injective (r s : CompileReason) (h : r.code = s.code) : r = s := by
  have := ofCode_code r
  rw [h, ofCode_code s] at this
  exact (Option.some.inj this).symm

theorem name_injective (r s : CompileReason) (h : r.name = s.name) : r = s := by
  cases r <;> cases s <;> first | rfl | exact absurd h (by decide)

end CompileReason

/-- A refusal: the reason, and the path of child indices from the
    root to the refused subexpression.  Children are numbered in
    constructor order: `ite c t e` is 0, 1, 2; binary operators are
    0, 1; `repeat count step init` is 0, 1, 2; the body of the step
    `lam` is child 0 of the step. -/
structure CompileError where
  reason : CompileReason
  path : List Nat
deriving DecidableEq, Repr

def CompileError.under (i : Nat) (err : CompileError) : CompileError :=
  { err with path := i :: err.path }

/-- `lcompile` that reports why and where it refused. -/
def lcompileE : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → List Slot →
    Except CompileError (List LInstr)
  | _, _, .litNat n, _ => .ok [.op (.pushNat n)]
  | _, _, .litInt n, _ => .ok [.op (.pushInt n)]
  | _, _, .litBool b, _ => .ok [.op (.pushBool b)]
  | _, τ, .var x, ρ =>
      if firstOrder τ then
        match ρ[x.index]? with
        | some (.env i) => .ok [.op (.load i)]
        | some (.stk d) => .ok [.pick d]
        | none => .error ⟨.unboundVar, []⟩
      else .error ⟨.higherOrderVar, []⟩
  | _, _, .lam _, _ => .error ⟨.lamValue, []⟩
  | _, _, .app _ _, _ => .error ⟨.appCall, []⟩
  | _, _, .ite c t e, ρ =>
      match lcompileE c ρ, lcompileE t ρ, lcompileE e ρ with
      | .ok cc, .ok ct, .ok ce =>
          .ok (cc ++ (.jmpIfFalse (ct.length + 1) ::
            (ct ++ (.jmp ce.length :: ce))))
      | .error err, _, _ => .error (err.under 0)
      | .ok _, .error err, _ => .error (err.under 1)
      | .ok _, .ok _, .error err => .error (err.under 2)
  | _, _, .add a b, ρ =>
      match lcompileE a ρ, lcompileE b (ρ.map Slot.shift) with
      | .ok ca, .ok cb => .ok (ca ++ (cb ++ [.op .add]))
      | .error err, _ => .error (err.under 0)
      | .ok _, .error err => .error (err.under 1)
  | _, _, .sub a b, ρ =>
      match lcompileE a ρ, lcompileE b (ρ.map Slot.shift) with
      | .ok ca, .ok cb => .ok (ca ++ (cb ++ [.op .sub]))
      | .error err, _ => .error (err.under 0)
      | .ok _, .error err => .error (err.under 1)
  | _, _, .mul a b, ρ =>
      match lcompileE a ρ, lcompileE b (ρ.map Slot.shift) with
      | .ok ca, .ok cb => .ok (ca ++ (cb ++ [.op .mul]))
      | .error err, _ => .error (err.under 0)
      | .ok _, .error err => .error (err.under 1)
  | _, _, .lt a b, ρ =>
      match lcompileE a ρ, lcompileE b (ρ.map Slot.shift) with
      | .ok ca, .ok cb => .ok (ca ++ (cb ++ [.op .lt]))
      | .error err, _ => .error (err.under 0)
      | .ok _, .error err => .error (err.under 1)
  | _, _, .eqNat a b, ρ =>
      match lcompileE a ρ, lcompileE b (ρ.map Slot.shift) with
      | .ok ca, .ok cb => .ok (ca ++ (cb ++ [.op .eqNat]))
      | .error err, _ => .error (err.under 0)
      | .ok _, .error err => .error (err.under 1)
  | _, τ, .repeat count (.lam body) init, ρ =>
      if firstOrder τ then
        match lcompileE init ρ, lcompileE count (ρ.map Slot.shift),
            lcompileE body (.stk 0 :: ρ.map Slot.shift) with
        | .ok ci, .ok cc, .ok cb => .ok (ci ++ (cc ++ [.loop cb]))
        | .error err, _, _ => .error (err.under 2)
        | .ok _, .error err, _ => .error (err.under 0)
        | .ok _, .ok _, .error err => .error ((err.under 0).under 1)
      else .error ⟨.higherOrderLoop, []⟩
  | _, _, .repeat _ _ _, _ => .error ⟨.loopStepNotLam, [1]⟩

private theorem toOption_bin {α : Type} (f : α → α → α)
    (x y : Except CompileError α) (i j : Nat) :
    Except.toOption
        (match x, y with
          | .ok a, .ok b => .ok (f a b)
          | .error err, _ => .error (err.under i)
          | .ok _, .error err => .error (err.under j)) =
      (match x.toOption, y.toOption with
        | some a, some b => some (f a b)
        | _, _ => none) := by
  cases x <;> cases y <;> rfl

/-- The report agrees with `lcompile`: same code on success, and an
    error exactly when `lcompile` refuses. -/
theorem lcompileE_toOption : ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (ρ : List Slot),
    (lcompileE e ρ).toOption = lcompile e ρ
  | _, _, .litNat _, _ => rfl
  | _, _, .litInt _, _ => rfl
  | _, _, .litBool _, _ => rfl
  | _, τ, .var x, ρ => by
      simp only [lcompileE, lcompile]
      split
      · cases ρ[x.index]? with
        | none => rfl
        | some s => cases s <;> rfl
      · rfl
  | _, _, .lam _, _ => rfl
  | _, _, .app _ _, _ => rfl
  | _, _, .ite c t e, ρ => by
      have hc := lcompileE_toOption c ρ
      have ht := lcompileE_toOption t ρ
      have he := lcompileE_toOption e ρ
      simp only [lcompileE, lcompile, ← hc, ← ht, ← he]
      cases lcompileE c ρ <;> cases lcompileE t ρ <;> cases lcompileE e ρ <;> rfl
  | _, _, .add a b, ρ => by
      have ha := lcompileE_toOption a ρ
      have hb := lcompileE_toOption b (ρ.map Slot.shift)
      simp only [lcompileE, lcompile, ← ha, ← hb]
      cases lcompileE a ρ <;> cases lcompileE b (ρ.map Slot.shift) <;> rfl
  | _, _, .sub a b, ρ => by
      have ha := lcompileE_toOption a ρ
      have hb := lcompileE_toOption b (ρ.map Slot.shift)
      simp only [lcompileE, lcompile, ← ha, ← hb]
      cases lcompileE a ρ <;> cases lcompileE b (ρ.map Slot.shift) <;> rfl
  | _, _, .mul a b, ρ => by
      have ha := lcompileE_toOption a ρ
      have hb := lcompileE_toOption b (ρ.map Slot.shift)
      simp only [lcompileE, lcompile, ← ha, ← hb]
      cases lcompileE a ρ <;> cases lcompileE b (ρ.map Slot.shift) <;> rfl
  | _, _, .lt a b, ρ => by
      have ha := lcompileE_toOption a ρ
      have hb := lcompileE_toOption b (ρ.map Slot.shift)
      simp only [lcompileE, lcompile, ← ha, ← hb]
      cases lcompileE a ρ <;> cases lcompileE b (ρ.map Slot.shift) <;> rfl
  | _, _, .eqNat a b, ρ => by
      have ha := lcompileE_toOption a ρ
      have hb := lcompileE_toOption b (ρ.map Slot.shift)
      simp only [lcompileE, lcompile, ← ha, ← hb]
      cases lcompileE a ρ <;> cases lcompileE b (ρ.map Slot.shift) <;> rfl
  | _, τ, .repeat count (.lam body) init, ρ => by
      have hi := lcompileE_toOption init ρ
      have hc := lcompileE_toOption count (ρ.map Slot.shift)
      have hb := lcompileE_toOption body (.stk 0 :: ρ.map Slot.shift)
      simp only [lcompileE, lcompile, ← hi, ← hc, ← hb]
      split
      · cases lcompileE init ρ <;> cases lcompileE count (ρ.map Slot.shift) <;>
          cases lcompileE body (.stk 0 :: ρ.map Slot.shift) <;> rfl
      · rfl
  | _, _, .repeat _ (.var _) _, _ => rfl
  | _, _, .repeat _ (.app _ _) _, _ => rfl
  | _, _, .repeat _ (.ite _ _ _) _, _ => rfl
  | _, _, .repeat _ (.repeat _ _ _) _, _ => rfl

/-- Success of the report is success of `lcompile`, with the same code. -/
theorem lcompileE_ok_iff {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (ρ : List Slot)
    (code : List LInstr) : lcompileE e ρ = .ok code ↔ lcompile e ρ = some code := by
  rw [← lcompileE_toOption]
  cases lcompileE e ρ <;> simp [Except.toOption]

/-- An error is reported exactly when `lcompile` refuses: no false
    alarm, and no silent refusal. -/
theorem lcompileE_error_iff {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (ρ : List Slot) :
    (∃ err, lcompileE e ρ = .error err) ↔ lcompile e ρ = none := by
  rw [← lcompileE_toOption]
  cases lcompileE e ρ <;> simp [Except.toOption]

/-! ### Fuel shortfall -/

/-- A fuel shortfall: the fuel granted and the exact fuel needed. -/
structure FuelReport where
  granted : Nat
  needed : Nat
deriving DecidableEq, Repr

/-- Report a shortfall when the grant is below the exact cost. -/
def fuelReport {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : Env Γ) (granted : Nat) :
    Option FuelReport :=
  if granted < lcost e env then some ⟨granted, lcost e env⟩ else none

/-- A shortfall report is exact: the granted fuel does not finish the
    run, the needed fuel does, and any fuel below the needed fuel does
    not. -/
theorem fuelReport_some {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack granted : Nat) (hs : ldepth e ≤ maxStack) (r : FuelReport)
    (hr : fuelReport e env granted = some r) :
    r.granted = granted ∧ granted < r.needed ∧
      lrun maxStack r.needed vals code = .cont [val] 0 ∧
      ∀ fuel, fuel < r.needed → ∀ s' fuel',
        lrun maxStack fuel vals code ≠ .cont s' fuel' := by
  unfold fuelReport at hr
  split at hr
  · rename_i hlt
    cases hr
    refine ⟨rfl, hlt, ?_, ?_⟩
    · simpa using lrun_correct e env henv hcomp hval maxStack 0 hs
    · intro fuel hf s' fuel'
      exact lrun_fuel_minimal e env henv hcomp hval maxStack fuel hs hf s' fuel'
  · cases hr

/-- No report means the granted fuel is enough, with
    `granted - lcost e env` left over. -/
theorem fuelReport_none {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack granted : Nat) (hs : ldepth e ≤ maxStack)
    (hr : fuelReport e env granted = none) :
    lrun maxStack granted vals code = .cont [val] (granted - lcost e env) := by
  unfold fuelReport at hr
  split at hr
  · cases hr
  · rename_i hge
    have := lrun_correct e env henv hcomp hval maxStack (granted - lcost e env) hs
    rwa [show lcost e env + (granted - lcost e env) = granted by omega] at this

/-! ### JSON -/

private def natList (xs : List Nat) : String :=
  "[" ++ ",".intercalate (xs.map toString) ++ "]"

def CompileError.toJson (err : CompileError) : String :=
  "{\"kind\":\"compile_error\",\"code\":" ++ toString err.reason.code ++
    ",\"reason\":\"" ++ err.reason.name ++ "\",\"path\":" ++ natList err.path ++ "}"

def FuelReport.toJson (r : FuelReport) : String :=
  "{\"kind\":\"fuel_short\",\"granted\":" ++ toString r.granted ++
    ",\"needed\":" ++ toString r.needed ++ "}"

end AxiomVM
