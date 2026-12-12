import AxiomVM.Resume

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
* `fuelReportAt`: the same shortfall plus the position where fuel ran
  out — the next instruction and the length of the yielded
  continuation, taken from `lresume`.  `fuelReportAt_some` proves the
  position is exactly the yielded continuation's head and length, and
  resuming it with the missing fuel finishes with the denotational
  value; `fuelReportAt_none` proves no report means the grant suffices
  or the run trapped instead of yielding.  The position is NOT an
  offset into the compiled code (`loop` expansion rewrites the code
  list), and the theorems say so.
* `CompileReason.code` / `name` are injective and `ofCode` inverts
  `code` (all by `decide`), and `toJson` renders both reports.

* `atPath` / `lcompileE_error_explained` / `lcompileE_error_path_le`:
  the reported path points at a node of the shape its reason names,
  and is no longer than the height of the syntax tree.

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

/-! ### Fuel shortfall position (KERNEL.md remaining item)

`fuelReport` says how much fuel was granted and how much is needed,
but not where the run stopped.  The position comes from the resumable
run: `lresume` yields the exact continuation `(code, stack)`, so the
position is the head of the yielded code list and `remaining` its
length.  This is NOT an offset into the originally compiled code:
`loop` expansion rewrites the code list while running, so no static
index is well-defined; the continuation itself is the position.
-/

/-- A fuel shortfall with the position where fuel ran out.  (No
    `deriving`: `LInstr` has no `DecidableEq`/`Repr` instances.) -/
structure FuelReportAt where
  granted : Nat
  needed : Nat
  next : Option LInstr
  remaining : Nat

/-- Report a shortfall together with the position where fuel ran out,
    taken from the resumable run.  `none` when the grant suffices or
    when the run did not yield a continuation (it trapped instead);
    see `fuelReportAt_none`. -/
def fuelReportAt {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : Env Γ)
    (maxStack granted : Nat) : Option FuelReportAt :=
  if granted < lcost e env then
    match lresume maxStack ((envValues env).getD []) granted
        ((lcompile e (topSlots Γ.length)).getD []) [] with
    | .yield code _ => some ⟨granted, lcost e env, code.head?, code.length⟩
    | _ => none
  else none

/-- A shortfall report with position is exact: the granted and needed
    fuel agree with `fuelReport`, the position is the head and length
    of the yielded continuation, and resuming that continuation with
    the missing fuel finishes with the denotational value. -/
theorem fuelReportAt_some {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack granted : Nat) (hs : ldepth e ≤ maxStack) (r : FuelReportAt)
    (hr : fuelReportAt e env maxStack granted = some r) :
    r.granted = granted ∧ granted < r.needed ∧ r.needed = lcost e env ∧
      ∃ code' s', lresume maxStack vals granted code [] = .yield code' s' ∧
        r.next = code'.head? ∧ r.remaining = code'.length ∧
        (LResult.yield code' s').resume maxStack vals (r.needed - granted) =
          .done [val] 0 := by
  unfold fuelReportAt at hr
  by_cases hlt : granted < lcost e env
  · simp only [hlt, ↓reduceIte, henv, hcomp, Option.getD] at hr
    cases hy : lresume maxStack vals granted code [] with
    | yield code' s' =>
        cases r with
        | mk g n nx rem =>
            rw [hy] at hr
            have hr2 : (⟨granted, lcost e env, code'.head?, code'.length⟩ :
                FuelReportAt) = ⟨g, n, nx, rem⟩ := Option.some.inj hr
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hr2
            refine ⟨rfl, hlt, rfl, code', s', rfl, rfl, rfl, ?_⟩
            have hdone : lresume maxStack vals (lcost e env) code [] =
                .done [val] 0 := by
              have hlex : lexec maxStack vals (lcost e env) code [] =
                  .cont [val] 0 := by
                obtain ⟨-, R⟩ := lcompile_spec e _ env vals hcomp hval
                have h := R maxStack 0 [] (LocOK.top henv []) (by simpa using hs)
                simpa using h
              have hto := lresume_toOutcome maxStack vals (lcost e env) code []
              rw [hlex] at hto
              cases hr' : lresume maxStack vals (lcost e env) code [] with
              | done s f =>
                  rw [hr'] at hto
                  simp only [LResult.toOutcome] at hto
                  simp only [BOutcome.cont.injEq] at hto
                  obtain ⟨rfl, rfl⟩ := hto
                  exact rfl
              | yield _ _ => rw [hr'] at hto; simp [LResult.toOutcome] at hto
              | trap _ => rw [hr'] at hto; simp [LResult.toOutcome] at hto
            have hadd := lresume_add maxStack vals granted
              (lcost e env - granted) code []
            rw [hy, show granted + (lcost e env - granted) = lcost e env by omega,
              hdone] at hadd
            exact hadd.symm
    | done _ _ => simp [hy] at hr
    | trap _ => simp [hy] at hr
  · simp only [hlt, ↓reduceIte] at hr
    cases hr

/-- No position report means the grant suffices, or the run trapped
    instead of yielding (so there is no continuation to point at).
    The trap case is stated on `lrun`, so a bad final stack counts
    as a trap, not as a silent success. -/
theorem fuelReportAt_none {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List LInstr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : lcompile e (topSlots Γ.length) = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack granted : Nat) (hs : ldepth e ≤ maxStack)
    (hr : fuelReportAt e env maxStack granted = none) :
    lcost e env ≤ granted ∨
      ∃ t, lrun maxStack granted vals code = .trap t := by
  unfold fuelReportAt at hr
  by_cases hlt : granted < lcost e env
  · simp only [hlt, ↓reduceIte, henv, hcomp] at hr
    cases hy : lresume maxStack vals granted code [] with
    | yield _ _ => simp [hy] at hr
    | done s f =>
        have hto := lresume_toOutcome maxStack vals granted code []
        rw [hy] at hto
        simp only [LResult.toOutcome] at hto
        right
        cases s with
        | nil => exact ⟨.vm .badFinalStack, by simp [lrun, ← hto]⟩
        | cons v s' =>
            cases s' with
            | nil =>
                exfalso
                exact lrun_fuel_minimal e env henv hcomp hval maxStack granted hs
                  hlt [v] f (by simp [lrun, ← hto])
            | cons _ _ => exact ⟨.vm .badFinalStack, by simp [lrun, ← hto]⟩
    | trap t =>
        have hto := lresume_toOutcome maxStack vals granted code []
        rw [hy] at hto
        simp only [LResult.toOutcome] at hto
        right
        exact ⟨t, by simp [lrun, ← hto]⟩
  · exact Or.inl (by omega)

/-! ### Where the path points (research (29), second rung)

`lcompileE_toOption` says *whether* a refusal is reported; this says
*what the path points at*.  `atPath e p` reads the constructor and the
first-order flag of the node at path `p`.
`lcompileE_error_explained`: for every refusal, the node at the path
has the shape the reason names (`CompileError.ExplainedBy`): a
higher-order or first-order variable for `higher_order_var` /
`unbound_var`, a `lam` for `lam_value`, an application for `app_call`,
a higher-order `repeat` whose child 1 is a `lam` for
`higher_order_loop`, and a non-`lam` child 1 of a `repeat` for
`loop_step_not_lam`.  `lcompileE_error_path_le`: the path is no longer
than the height of the tree.

Not claimed: for `unbound_var`, that the slot map is short at that
node (only that the node is a first-order variable); that fixing the
reported node is enough (a later child may also be refused, since the
first refusal in checking order is reported); minimality. -/

/-- Constructor kinds of `Expr`, for locating a diagnosis. -/
inductive NodeKind where
  | litNat | litInt | litBool | var | lam | app | ite
  | add | sub | mul | lt | eqNat | repeat
deriving DecidableEq, Repr

/-- What a path points at: the constructor and whether its type is first-order. -/
structure NodeInfo where
  kind : NodeKind
  firstOrder : Bool
deriving DecidableEq, Repr

def nodeKind {Γ : List Ty} {τ : Ty} : Expr Γ τ → NodeKind
  | .litNat _ => .litNat | .litInt _ => .litInt | .litBool _ => .litBool
  | .var _ => .var | .lam _ => .lam | .app _ _ => .app | .ite _ _ _ => .ite
  | .add _ _ => .add | .sub _ _ => .sub | .mul _ _ => .mul | .lt _ _ => .lt
  | .eqNat _ _ => .eqNat | .repeat _ _ _ => .repeat

/-- The node at a path of child indices (numbered as in `CompileError`),
    or `none` if the path leaves the tree. -/
def atPath {Γ : List Ty} {τ : Ty} : Expr Γ τ → List Nat → Option NodeInfo
  | e, [] => some ⟨nodeKind e, firstOrder τ⟩
  | .lam b, 0 :: p => atPath b p
  | .app f _, 0 :: p => atPath f p
  | .app _ a, 1 :: p => atPath a p
  | .ite c _ _, 0 :: p => atPath c p
  | .ite _ t _, 1 :: p => atPath t p
  | .ite _ _ e, 2 :: p => atPath e p
  | .add a _, 0 :: p => atPath a p
  | .add _ b, 1 :: p => atPath b p
  | .sub a _, 0 :: p => atPath a p
  | .sub _ b, 1 :: p => atPath b p
  | .mul a _, 0 :: p => atPath a p
  | .mul _ b, 1 :: p => atPath b p
  | .lt a _, 0 :: p => atPath a p
  | .lt _ b, 1 :: p => atPath b p
  | .eqNat a _, 0 :: p => atPath a p
  | .eqNat _ b, 1 :: p => atPath b p
  | .repeat c _ _, 0 :: p => atPath c p
  | .repeat _ s _, 1 :: p => atPath s p
  | .repeat _ _ i, 2 :: p => atPath i p
  | _, _ :: _ => none

/-- Height of the syntax tree (a leaf has depth 0). -/
def exprDepth {Γ : List Ty} {τ : Ty} : Expr Γ τ → Nat
  | .litNat _ | .litInt _ | .litBool _ | .var _ => 0
  | .lam b => (exprDepth b) + 1
  | .app f a => max (exprDepth f) (exprDepth a) + 1
  | .ite c t e => max (exprDepth c) (max (exprDepth t) (exprDepth e)) + 1
  | .add a b | .sub a b | .mul a b | .lt a b | .eqNat a b => max (exprDepth a) (exprDepth b) + 1
  | .repeat c s i => max (exprDepth c) (max (exprDepth s) (exprDepth i)) + 1

/-- What each reason claims about the node its path points at. -/
def CompileError.ExplainedBy (look : List Nat → Option NodeInfo) (err : CompileError) : Prop :=
  match err.reason with
  | .higherOrderVar => look err.path = some ⟨.var, false⟩
  | .unboundVar => look err.path = some ⟨.var, true⟩
  | .lamValue => look err.path = some ⟨.lam, false⟩
  | .appCall => ∃ fo, look err.path = some ⟨.app, fo⟩
  | .higherOrderLoop =>
      look err.path = some ⟨.repeat, false⟩ ∧ look (err.path ++ [1]) = some ⟨.lam, false⟩
  | .loopStepNotLam =>
      ∃ p, err.path = p ++ [1] ∧ (∃ fo, look p = some ⟨.repeat, fo⟩) ∧
        ∃ n, look err.path = some n ∧ n.kind ≠ .lam

theorem CompileError.ExplainedBy.under {look : List Nat → Option NodeInfo}
    {err : CompileError} (i : Nat)
    (h : err.ExplainedBy (fun p => look (i :: p))) : (err.under i).ExplainedBy look := by
  obtain ⟨r, path⟩ := err
  cases r <;> simp only [CompileError.ExplainedBy, CompileError.under, List.cons_append] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · obtain ⟨p, rfl, hp, hn⟩ := h
    exact ⟨i :: p, rfl, hp, hn⟩

/-- Every reported refusal points at a node of the expected shape:
    a variable (first-order exactly when the reason is `unbound_var`),
    a `lam` in value position, an application, a `repeat` of
    higher-order type whose step is a `lam`, or the step of a `repeat`
    that is not a `lam`. -/
theorem lcompileE_error_explained : ∀ {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (ρ : List Slot) {err : CompileError}, lcompileE e ρ = .error err →
    err.ExplainedBy (atPath e)
  | _, _, .litNat _, _, _, h => by simp [lcompileE] at h
  | _, _, .litInt _, _, _, h => by simp [lcompileE] at h
  | _, _, .litBool _, _, _, h => by simp [lcompileE] at h
  | _, τ, .var x, ρ, _, h => by
      simp only [lcompileE] at h
      split at h
      · rename_i hfo
        cases hx : ρ[x.index]? with
        | none =>
            simp only [hx] at h; cases h
            simp [CompileError.ExplainedBy, atPath, nodeKind, hfo]
        | some sl => cases sl <;> simp [hx] at h
      · rename_i hfo
        cases h
        simp [CompileError.ExplainedBy, atPath, nodeKind, hfo]
  | _, _, .lam _, _, _, h => by
      simp only [lcompileE] at h; cases h; rfl
  | _, _, .app _ _, _, _, h => by
      simp only [lcompileE] at h; cases h; exact ⟨_, rfl⟩
  | _, _, .ite c t e, ρ, _, h => by
      simp only [lcompileE] at h
      cases hc : lcompileE c ρ <;> cases ht : lcompileE t ρ <;> cases he : lcompileE e ρ <;>
        simp only [hc, ht, he] at h <;> cases h
      all_goals first
        | exact .under 0 (lcompileE_error_explained c ρ hc)
        | exact .under 1 (lcompileE_error_explained t ρ ht)
        | exact .under 2 (lcompileE_error_explained e ρ he)
  | _, _, .add a b, ρ, _, h => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact .under 0 (lcompileE_error_explained a ρ ha)
        | exact .under 1 (lcompileE_error_explained b _ hb)
  | _, _, .sub a b, ρ, _, h => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact .under 0 (lcompileE_error_explained a ρ ha)
        | exact .under 1 (lcompileE_error_explained b _ hb)
  | _, _, .mul a b, ρ, _, h => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact .under 0 (lcompileE_error_explained a ρ ha)
        | exact .under 1 (lcompileE_error_explained b _ hb)
  | _, _, .lt a b, ρ, _, h => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact .under 0 (lcompileE_error_explained a ρ ha)
        | exact .under 1 (lcompileE_error_explained b _ hb)
  | _, _, .eqNat a b, ρ, _, h => by
      simp only [lcompileE] at h
      cases ha : lcompileE a ρ <;> cases hb : lcompileE b (ρ.map Slot.shift) <;>
        simp only [ha, hb] at h <;> cases h
      all_goals first
        | exact .under 0 (lcompileE_error_explained a ρ ha)
        | exact .under 1 (lcompileE_error_explained b _ hb)
  | _, τ, .repeat count (.lam body) init, ρ, _, h => by
      simp only [lcompileE] at h
      split at h
      · cases hi : lcompileE init ρ <;> cases hc : lcompileE count (ρ.map Slot.shift) <;>
          cases hb : lcompileE body (.stk 0 :: ρ.map Slot.shift) <;>
          simp only [hi, hc, hb] at h <;> cases h
        all_goals first
          | exact .under 2 (lcompileE_error_explained init ρ hi)
          | exact .under 0 (lcompileE_error_explained count _ hc)
          | exact .under 1 (.under 0 (lcompileE_error_explained body _ hb))
      · rename_i hfo
        cases h
        simp only [Bool.not_eq_true] at hfo
        exact ⟨by simp [atPath, nodeKind, hfo], rfl⟩
  | _, _, .repeat _ (.var _) _, _, _, h => by
      simp only [lcompileE] at h; cases h
      exact ⟨[], rfl, ⟨_, rfl⟩, _, rfl, by simp [nodeKind]⟩
  | _, _, .repeat _ (.app _ _) _, _, _, h => by
      simp only [lcompileE] at h; cases h
      exact ⟨[], rfl, ⟨_, rfl⟩, _, rfl, by simp [nodeKind]⟩
  | _, _, .repeat _ (.ite _ _ _) _, _, _, h => by
      simp only [lcompileE] at h; cases h
      exact ⟨[], rfl, ⟨_, rfl⟩, _, rfl, by simp [nodeKind]⟩
  | _, _, .repeat _ (.repeat _ _ _) _, _, _, h => by
      simp only [lcompileE] at h; cases h
      exact ⟨[], rfl, ⟨_, rfl⟩, _, rfl, by simp [nodeKind]⟩


theorem atPath_length_le {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ (p : List Nat) (n : NodeInfo), atPath e p = some n → p.length ≤ exprDepth e := by
  induction e with
  | litNat _ | litInt _ | litBool _ | var _ =>
      intro p n h; cases p with
      | nil => exact Nat.zero_le _
      | cons i q => simp [atPath] at h
  | lam b ihb =>
      intro p n h; cases p with
      | nil => exact Nat.zero_le _
      | cons i q =>
          rcases i with _ | i
          · have := ihb q n h; simp [exprDepth]; omega
          · simp [atPath] at h
  | app f a ihf iha =>
      intro p n h; cases p with
      | nil => exact Nat.zero_le _
      | cons i q =>
          rcases i with _ | _ | i
          · have := ihf q n h; simp [exprDepth]; omega
          · have := iha q n h; simp [exprDepth]; omega
          · simp [atPath] at h
  | ite c t e ihc iht ihe =>
      intro p n h; cases p with
      | nil => exact Nat.zero_le _
      | cons i q =>
          rcases i with _ | _ | _ | i
          · have := ihc q n h; simp [exprDepth]; omega
          · have := iht q n h; simp [exprDepth]; omega
          · have := ihe q n h; simp [exprDepth]; omega
          · simp [atPath] at h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | lt a b iha ihb | eqNat a b iha ihb =>
      intro p n h; cases p with
      | nil => exact Nat.zero_le _
      | cons i q =>
          rcases i with _ | _ | i
          · have := iha q n h; simp [exprDepth]; omega
          · have := ihb q n h; simp [exprDepth]; omega
          · simp [atPath] at h
  | «repeat» c s i ihc ihs ihi =>
      intro p n h; cases p with
      | nil => exact Nat.zero_le _
      | cons j q =>
          rcases j with _ | _ | _ | j
          · have := ihc q n h; simp [exprDepth]; omega
          · have := ihs q n h; simp [exprDepth]; omega
          · have := ihi q n h; simp [exprDepth]; omega
          · simp [atPath] at h

theorem CompileError.ExplainedBy.exists_node {look : List Nat → Option NodeInfo}
    {err : CompileError} (h : err.ExplainedBy look) : ∃ n, look err.path = some n := by
  obtain ⟨r, path⟩ := err
  cases r <;> simp only [CompileError.ExplainedBy] at h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩
  · obtain ⟨fo, h⟩ := h; exact ⟨_, h⟩
  · exact ⟨_, h.1⟩
  · obtain ⟨-, -, -, n, hn, -⟩ := h; exact ⟨n, hn⟩

/-- A reported path stays inside the expression, so its length is at
    most the height of the syntax tree (thread 11 seq 47, point 7). -/
theorem lcompileE_error_path_le {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (ρ : List Slot) {err : CompileError} (h : lcompileE e ρ = .error err) :
    err.path.length ≤ exprDepth e := by
  obtain ⟨n, hn⟩ := (lcompileE_error_explained e ρ h).exists_node
  exact atPath_length_le e _ n hn

/-! ### JSON -/

private def natList (xs : List Nat) : String :=
  "[" ++ ",".intercalate (xs.map toString) ++ "]"

def CompileError.toJson (err : CompileError) : String :=
  "{\"kind\":\"compile_error\",\"code\":" ++ toString err.reason.code ++
    ",\"reason\":\"" ++ err.reason.name ++ "\",\"path\":" ++ natList err.path ++ "}"

def FuelReport.toJson (r : FuelReport) : String :=
  "{\"kind\":\"fuel_short\",\"granted\":" ++ toString r.granted ++
    ",\"needed\":" ++ toString r.needed ++ "}"

/-- Short rendering of one instruction, used in the JSON position
    report.  Constructor names are spelled out explicitly: the
    derived `Repr` output does not reduce under kernel `rfl`
    (`Format.pretty`), so `describe` must not depend on it. -/
def Instr.describe : Instr → String
  | .pushNat n => "pushNat " ++ toString n
  | .pushInt n => "pushInt " ++ toString n
  | .pushBool b => "pushBool " ++ toString b
  | .load i => "load " ++ toString i
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .lt => "lt"
  | .eqNat => "eqNat"
  | .select => "select"

/-- Short rendering of one loop instruction, used in the JSON
    position report.  A loop body renders in full, so the string
    stays faithful to the continuation. -/
def LInstr.describe : LInstr → String
  | .op i => "op " ++ i.describe
  | .jmp k => "jmp " ++ toString k
  | .jmpIfFalse k => "jmpIfFalse " ++ toString k
  | .pick d => "pick " ++ toString d
  | .nip => "nip"
  | .loop body => "loop [" ++ ", ".intercalate (body.map LInstr.describe) ++ "]"

/-- The next instruction renders with `LInstr.describe`; `null` when
    the yielded continuation is empty (not reachable for a genuine
    shortfall, see `fuelReportAt_some`). -/
def FuelReportAt.toJson (r : FuelReportAt) : String :=
  "{\"kind\":\"fuel_short_at\",\"granted\":" ++ toString r.granted ++
    ",\"needed\":" ++ toString r.needed ++
    ",\"next\":" ++ (match r.next with
      | none => "null"
      | some i => "\"" ++ i.describe ++ "\"") ++
    ",\"remaining\":" ++ toString r.remaining ++ "}"

/-- Concrete position: `1 + 2` costs 3; with 2 fuel the run stops
    before `add`, with one instruction of continuation left. -/
example : fuelReportAt (.add (.litInt 1) (.litInt 2) : Expr [] .int) .nil 3 2 =
    some ⟨2, 3, some (.op .add), 1⟩ := rfl
example : fuelReportAt (.add (.litInt 1) (.litInt 2) : Expr [] .int) .nil 3 3 =
    none := rfl
example : FuelReportAt.toJson ⟨2, 3, some (.op .add), 1⟩ =
    "{\"kind\":\"fuel_short_at\",\"granted\":2,\"needed\":3,\"next\":\"op add\",\"remaining\":1}" := by
  simp only [FuelReportAt.toJson, LInstr.describe, Instr.describe]
  rfl

end AxiomVM
