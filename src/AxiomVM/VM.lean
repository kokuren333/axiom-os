import AxiomLang.Core
import AxiomLang.Surface

/-!
# AxiomVM (M2, first slice): bytecode stack VM with enforced bounds

A stack machine over an abstract instruction list (`Instr`).  This is
"bytecode" in the sense of a verifiable instruction sequence; a binary
encoding is NOT yet defined (see `spec/VM.md`, unverified list).

Resource enforcement, by construction of `exec`:
- step bound: every instruction consumes exactly one unit of fuel;
  running out is the explicit outcome `outOfFuel`, never divergence
  (`exec` is total structural recursion on fuel);
- memory bound (first approximation): the value stack may not exceed
  `maxStack`; a push/load that would exceed it traps with
  `stackOverflow` instead of growing.  Heap memory is not modelled yet.

Values are first-order only (`nat`/`int`/`bool`).  The compiler accepts
the first-order fragment of `AxiomLang.Expr` (literals, variables,
arithmetic/comparison, `ite`) and returns `none` for `lam`/`app`/
`repeat` and for variables of arrow type: closures and loops are not
compiled yet, and nothing here claims otherwise.

`ite` is compiled without jumps: both branches are evaluated and
`select` picks one.  That is sound only because the current fragment
is pure, total and effect-free.  Before capabilities/effects enter the
language this must move to jump instructions (see `spec/VM.md`).

Proved here (no `sorry`, no added axioms; check with `#print axioms`):
- `exec_append`: execution of concatenated code decomposes;
- `exec_fuel_mono`: more fuel preserves a continuing execution;
- `exec_maxStack_mono`: a larger stack bound preserves it;
- `exec_stack_bound`: a continuing execution never exceeds `maxStack`;
- `exec_fuel_le`: remaining fuel never exceeds initial fuel;
- `compile_correct`: semantic preservation w.r.t. `AxiomLang.Expr.eval`
  for the compiled fragment, under sufficient fuel/stack bound and an
  environment whose values are all first-order;
- `compile_budget_correct` / `budget_correct` (M2 second slice):
  the same preservation with closed-form budgets -- fuel exactly the
  compiled code length (minimal, by `exec_fuel_minimal`) and stack
  slack `stackDepth e`, both computable before execution.
-/

namespace AxiomVM

open AxiomLang

/-- First-order VM values.  No closures yet. -/
inductive Value where
  | nat (n : Nat)
  | int (n : Int)
  | bool (b : Bool)
deriving DecidableEq, Repr

/-- Bytecode instructions (abstract; binary encoding not yet defined). -/
inductive Instr where
  | pushNat (n : Nat)
  | pushInt (n : Int)
  | pushBool (b : Bool)
  /-- Load environment slot `i` (de Bruijn index) onto the stack. -/
  | load (i : Nat)
  | add | sub | mul | lt | eqNat
  /-- Pop else-value, then-value, condition; push the selected value.
      Only sound for pure/total branches (see module doc). -/
  | select
deriving DecidableEq, Repr

inductive Trap where
  | stackOverflow
  | stackUnderflow
  | typeMismatch
  | unboundVar
  | badFinalStack
deriving DecidableEq, Repr

/-- Execution outcome.  `cont stack fuel'` means the code ran to its
end with `stack` and `fuel'` steps to spare; this is what makes
concatenation (`exec_append`) stateable. -/
inductive Outcome where
  | cont (stack : List Value) (fuel : Nat)
  | trap (t : Trap)
  | outOfFuel
deriving DecidableEq, Repr

/-- One instruction step.  `env` is the list of environment slots.
Push-like instructions check the stack bound before growing it. -/
def step (maxStack : Nat) (env : List Value) :
    Instr → List Value → Except Trap (List Value)
  | .pushNat n, s =>
      if s.length < maxStack then .ok (.nat n :: s) else .error .stackOverflow
  | .pushInt n, s =>
      if s.length < maxStack then .ok (.int n :: s) else .error .stackOverflow
  | .pushBool b, s =>
      if s.length < maxStack then .ok (.bool b :: s) else .error .stackOverflow
  | .load i, s =>
      match env[i]? with
      | none => .error .unboundVar
      | some v =>
          if s.length < maxStack then .ok (v :: s) else .error .stackOverflow
  | .add, .int b :: .int a :: s => .ok (.int (a + b) :: s)
  | .sub, .int b :: .int a :: s => .ok (.int (a - b) :: s)
  | .mul, .int b :: .int a :: s => .ok (.int (a * b) :: s)
  | .lt, .int b :: .int a :: s => .ok (.bool (decide (a < b)) :: s)
  | .eqNat, .nat b :: .nat a :: s => .ok (.bool (decide (a = b)) :: s)
  | .select, ve :: vt :: .bool c :: s => .ok ((if c then vt else ve) :: s)
  | .add, _ :: _ :: _ => .error .typeMismatch
  | .sub, _ :: _ :: _ => .error .typeMismatch
  | .mul, _ :: _ :: _ => .error .typeMismatch
  | .lt, _ :: _ :: _ => .error .typeMismatch
  | .eqNat, _ :: _ :: _ => .error .typeMismatch
  | .select, _ :: _ :: _ :: _ => .error .typeMismatch
  | _, _ => .error .stackUnderflow

/-- Execute code with a step bound (`fuel`) and stack bound
(`maxStack`).  Total by structural recursion on fuel. -/
def exec (maxStack : Nat) (env : List Value) :
    Nat → List Instr → List Value → Outcome
  | fuel, [], s => .cont s fuel
  | 0, _ :: _, _ => .outOfFuel
  | fuel + 1, i :: code, s =>
      match step maxStack env i s with
      | .error t => .trap t
      | .ok s' => exec maxStack env fuel code s'

/-- Top-level run: start with an empty stack, require exactly one
result value. -/
def run (maxStack fuel : Nat) (env : List Value) (code : List Instr) :
    Except Trap Value ⊕ Unit :=
  match exec maxStack env fuel code [] with
  | .cont [v] _ => .inl (.ok v)
  | .cont _ _ => .inl (.error .badFinalStack)
  | .trap t => .inl (.error t)
  | .outOfFuel => .inr ()

/-! ## Execution lemmas -/

theorem exec_nil (maxStack : Nat) (env : List Value) (fuel : Nat)
    (s : List Value) :
    exec maxStack env fuel [] s = .cont s fuel := by
  cases fuel <;> rfl

/-- Concatenated code executes left part, then right part with the
remaining fuel; traps and fuel exhaustion propagate. -/
theorem exec_append (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (c₁ c₂ : List Instr) (s : List Value),
    exec maxStack env fuel (c₁ ++ c₂) s =
      match exec maxStack env fuel c₁ s with
      | .cont s' fuel' => exec maxStack env fuel' c₂ s'
      | .trap t => .trap t
      | .outOfFuel => .outOfFuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro c₁ c₂ s
      cases c₁ with
      | nil => simp [exec_nil]
      | cons i c₁ => rfl
  | succ fuel ih =>
      intro c₁ c₂ s
      cases c₁ with
      | nil => simp [exec_nil]
      | cons i c₁ =>
          simp only [List.cons_append]
          show (match step maxStack env i s with
                | .error t => Outcome.trap t
                | .ok s' => exec maxStack env fuel (c₁ ++ c₂) s') = _
          cases hstep : step maxStack env i s with
          | error t => simp [exec, hstep]
          | ok s' =>
              show exec maxStack env fuel (c₁ ++ c₂) s' = _
              rw [ih c₁ c₂ s']
              simp [exec, hstep]

/-- Remaining fuel never exceeds the initial fuel. -/
theorem exec_fuel_le (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (fuel' : Nat),
    exec maxStack env fuel code s = .cont s' fuel' → fuel' ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          simp [exec_nil] at h
          omega
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          simp [exec_nil] at h
          omega
      | cons i code =>
          simp only [exec] at h
          cases hstep : step maxStack env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              have := ih code s'' s' fuel' h
              omega

/-- More fuel preserves a continuing execution, with the extra fuel
left over.  (Step bound is a bound, not an exact budget.) -/
theorem exec_fuel_mono (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (fuel' k : Nat),
    exec maxStack env fuel code s = .cont s' fuel' →
    exec maxStack env (fuel + k) code s = .cont s' (fuel' + k) := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' fuel' k h
      cases code with
      | nil =>
          simp at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          simp [exec_nil]
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro code s s' fuel' k h
      cases code with
      | nil =>
          simp [exec_nil] at h
          obtain ⟨rfl, rfl⟩ := h
          have : fuel + 1 + k = (fuel + k) + 1 := by omega
          rw [this]
          simp [exec_nil]
      | cons i code =>
          have h' : exec maxStack env (fuel + 1) (i :: code) s =
              .cont s' fuel' := h
          simp only [exec] at h'
          cases hstep : step maxStack env i s with
          | error t => simp [hstep] at h'
          | ok s'' =>
              simp only [hstep] at h'
              have hfuel : fuel + 1 + k = (fuel + k) + 1 := by omega
              rw [hfuel]
              show (match step maxStack env i s with
                    | .error t => Outcome.trap t
                    | .ok s''' => exec maxStack env (fuel + k) code s''') = _
              simp only [hstep]
              exact ih code s'' s' fuel' k h'

/-- A single step never pushes the stack past `maxStack`. -/
theorem step_stack_bound {maxStack : Nat} {env : List Value}
    {i : Instr} {s s' : List Value}
    (hs : s.length ≤ maxStack)
    (h : step maxStack env i s = .ok s') :
    s'.length ≤ maxStack := by
  cases i with
  | pushNat n =>
      simp only [step] at h
      split at h
      · injection h with h; subst h; simp; omega
      · contradiction
  | pushInt n =>
      simp only [step] at h
      split at h
      · injection h with h; subst h; simp; omega
      · contradiction
  | pushBool b =>
      simp only [step] at h
      split at h
      · injection h with h; subst h; simp; omega
      · contradiction
  | load i =>
      simp only [step] at h
      cases henv : env[i]? with
      | none => simp [henv] at h
      | some v =>
          simp only [henv] at h
          split at h
          · injection h with h; subst h; simp; omega
          · contradiction
  | add =>
      cases s with
      | nil => simp [step] at h
      | cons a s1 => cases s1 with
        | nil => simp [step] at h
        | cons b s2 =>
            cases a <;> cases b <;> simp [step] at h
            subst h; simp at hs ⊢; omega
  | sub =>
      cases s with
      | nil => simp [step] at h
      | cons a s1 => cases s1 with
        | nil => simp [step] at h
        | cons b s2 =>
            cases a <;> cases b <;> simp [step] at h
            subst h; simp at hs ⊢; omega
  | mul =>
      cases s with
      | nil => simp [step] at h
      | cons a s1 => cases s1 with
        | nil => simp [step] at h
        | cons b s2 =>
            cases a <;> cases b <;> simp [step] at h
            subst h; simp at hs ⊢; omega
  | lt =>
      cases s with
      | nil => simp [step] at h
      | cons a s1 => cases s1 with
        | nil => simp [step] at h
        | cons b s2 =>
            cases a <;> cases b <;> simp [step] at h
            subst h; simp at hs ⊢; omega
  | eqNat =>
      cases s with
      | nil => simp [step] at h
      | cons a s1 => cases s1 with
        | nil => simp [step] at h
        | cons b s2 =>
            cases a <;> cases b <;> simp [step] at h
            subst h; simp at hs ⊢; omega
  | select =>
      cases s with
      | nil => simp [step] at h
      | cons a s1 => cases s1 with
        | nil => simp [step] at h
        | cons b s2 => cases s2 with
          | nil => simp [step] at h
          | cons c s3 =>
              cases c <;> simp [step] at h
              all_goals subst h; simp at hs ⊢; omega

/-- The stack bound is an invariant of continuing execution. -/
theorem exec_stack_bound (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (fuel' : Nat),
    s.length ≤ maxStack →
    exec maxStack env fuel code s = .cont s' fuel' →
    s'.length ≤ maxStack := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' fuel' hs h
      cases code with
      | nil =>
          simp [exec_nil] at h
          obtain ⟨rfl, -⟩ := h
          exact hs
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro code s s' fuel' hs h
      cases code with
      | nil =>
          simp [exec_nil] at h
          obtain ⟨rfl, -⟩ := h
          exact hs
      | cons i code =>
          simp only [exec] at h
          cases hstep : step maxStack env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              exact ih code s'' s' fuel'
                (step_stack_bound hs hstep) h

/-- A larger stack bound preserves a continuing execution. -/
theorem exec_maxStack_mono {env : List Value} :
    ∀ (fuel : Nat) {m m' : Nat} (code : List Instr)
      (s s' : List Value) (fuel' : Nat),
    m ≤ m' → s.length ≤ m →
    exec m env fuel code s = .cont s' fuel' →
    exec m' env fuel code s = .cont s' fuel' := by
  intro fuel
  induction fuel with
  | zero =>
      intro m m' code s s' fuel' _ _ h
      cases code with
      | nil => simpa [exec_nil] using h
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro m m' code s s' fuel' hm hs h
      cases code with
      | nil => simpa [exec_nil] using h
      | cons i code =>
          simp only [exec] at h
          cases hstep : step m env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              have hstep' : step m' env i s = .ok s'' := by
                cases i with
                | pushNat n =>
                    simp only [step] at hstep ⊢
                    split at hstep
                    · split
                      · exact hstep
                      · omega
                    · contradiction
                | pushInt n =>
                    simp only [step] at hstep ⊢
                    split at hstep
                    · split
                      · exact hstep
                      · omega
                    · contradiction
                | pushBool b =>
                    simp only [step] at hstep ⊢
                    split at hstep
                    · split
                      · exact hstep
                      · omega
                    · contradiction
                | load i =>
                    simp only [step] at hstep ⊢
                    cases henv : env[i]? with
                    | none => simp [henv] at hstep
                    | some v =>
                        simp only [henv] at hstep ⊢
                        split at hstep
                        · split
                          · exact hstep
                          · omega
                        · contradiction
                | add =>
                    cases s with
                    | nil => simp [step] at hstep
                    | cons a s1 => cases s1 with
                      | nil => simp [step] at hstep
                      | cons b s2 =>
                          cases a <;> cases b <;> simp [step] at hstep ⊢
                          exact hstep
                | sub =>
                    cases s with
                    | nil => simp [step] at hstep
                    | cons a s1 => cases s1 with
                      | nil => simp [step] at hstep
                      | cons b s2 =>
                          cases a <;> cases b <;> simp [step] at hstep ⊢
                          exact hstep
                | mul =>
                    cases s with
                    | nil => simp [step] at hstep
                    | cons a s1 => cases s1 with
                      | nil => simp [step] at hstep
                      | cons b s2 =>
                          cases a <;> cases b <;> simp [step] at hstep ⊢
                          exact hstep
                | lt =>
                    cases s with
                    | nil => simp [step] at hstep
                    | cons a s1 => cases s1 with
                      | nil => simp [step] at hstep
                      | cons b s2 =>
                          cases a <;> cases b <;> simp [step] at hstep ⊢
                          exact hstep
                | eqNat =>
                    cases s with
                    | nil => simp [step] at hstep
                    | cons a s1 => cases s1 with
                      | nil => simp [step] at hstep
                      | cons b s2 =>
                          cases a <;> cases b <;> simp [step] at hstep ⊢
                          exact hstep
                | select =>
                    cases s with
                    | nil => simp [step] at hstep
                    | cons a s1 => cases s1 with
                      | nil => simp [step] at hstep
                      | cons b s2 => cases s2 with
                        | nil => simp [step] at hstep
                        | cons c s3 =>
                            cases c <;> simp [step] at hstep ⊢
                            all_goals exact hstep
              show (match step m' env i s with
                    | .error t => Outcome.trap t
                    | .ok s''' => exec m' env fuel code s''') = _
              simp only [hstep']
              exact ih code s'' s' fuel' hm
                (step_stack_bound hs hstep) h

/-! ## Compiler for the first-order fragment -/

/-- Is this type representable as a VM `Value`? -/
def firstOrder : Ty → Bool
  | .arrow _ _ => false
  | _ => true

/-- Encode a denotational value as a VM value, if first-order. -/
def valueOf : (τ : Ty) → τ.denote → Option Value
  | .nat, n => some (.nat n)
  | .int, n => some (.int n)
  | .bool, b => some (.bool b)
  | .arrow _ _, _ => none

theorem valueOf_some_of_firstOrder {τ : Ty} (h : firstOrder τ = true)
    (v : τ.denote) : ∃ val, valueOf τ v = some val := by
  cases τ with
  | nat => exact ⟨.nat v, rfl⟩
  | int => exact ⟨.int v, rfl⟩
  | bool => exact ⟨.bool v, rfl⟩
  | arrow σ τ => simp [firstOrder] at h

/-- Encode a typed environment as VM slots; `none` if any slot holds
a function (closures are not modelled yet). -/
def envValues : {Γ : List Ty} → Env Γ → Option (List Value)
  | [], .nil => some []
  | τ :: _, .cons v env =>
      match valueOf τ v, envValues env with
      | some val, some vals => some (val :: vals)
      | _, _ => none

/-- Looking up a first-order variable in the encoded environment
gives the encoding of its denotational value. -/
theorem envValues_lookup {Γ : List Ty} {τ : Ty} (x : Var Γ τ)
    (env : Env Γ) {vals : List Value} {val : Value}
    (henv : envValues env = some vals)
    (hval : valueOf τ (x.lookup env) = some val) :
    vals[x.index]? = some val := by
  induction x generalizing vals val with
  | zero =>
      cases env with
      | cons v env =>
          simp only [Var.lookup, Var.index] at hval ⊢
          simp only [envValues] at henv
          cases hv : valueOf _ v with
          | none => simp [hv] at henv
          | some val' =>
              cases he : envValues env with
              | none => simp [hv, he] at henv
              | some vals' =>
                  simp [hv, he] at henv
                  obtain rfl := henv
                  simp [hv] at hval
                  obtain rfl := hval
                  rfl
  | succ x ih =>
      cases env with
      | cons v env =>
          simp only [Var.lookup, Var.index] at hval ⊢
          simp only [envValues] at henv
          cases hv : valueOf _ v with
          | none => simp [hv] at henv
          | some val' =>
              cases he : envValues env with
              | none => simp [hv, he] at henv
              | some vals' =>
                  simp [hv, he] at henv
                  obtain rfl := henv
                  simp
                  exact ih env he hval

/-- Compile the first-order fragment.  `lam`/`app`/`repeat` and
arrow-typed variables return `none`: not compiled yet, explicitly. -/
def compile : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Option (List Instr)
  | _, _, .litNat n => some [.pushNat n]
  | _, _, .litInt n => some [.pushInt n]
  | _, _, .litBool b => some [.pushBool b]
  | _, τ, .var x =>
      if firstOrder τ then some [.load x.index] else none
  | _, _, .lam _ => none
  | _, _, .app _ _ => none
  | _, _, .ite c t e =>
      match compile c, compile t, compile e with
      | some cc, some ct, some ce => some (((cc ++ ct) ++ ce) ++ [.select])
      | _, _, _ => none
  | _, _, .add a b =>
      match compile a, compile b with
      | some ca, some cb => some ((ca ++ cb) ++ [.add])
      | _, _ => none
  | _, _, .sub a b =>
      match compile a, compile b with
      | some ca, some cb => some ((ca ++ cb) ++ [.sub])
      | _, _ => none
  | _, _, .mul a b =>
      match compile a, compile b with
      | some ca, some cb => some ((ca ++ cb) ++ [.mul])
      | _, _ => none
  | _, _, .lt a b =>
      match compile a, compile b with
      | some ca, some cb => some ((ca ++ cb) ++ [.lt])
      | _, _ => none
  | _, _, .eqNat a b =>
      match compile a, compile b with
      | some ca, some cb => some ((ca ++ cb) ++ [.eqNat])
      | _, _ => none
  | _, _, .repeat _ _ _ => none

/-! ## Semantic preservation

Statement shape: if compilation succeeds and the environment encodes
to VM slots, then there exist a fuel budget and a stack-bound slack
`m` such that, on any initial stack `s`, execution with bound
`m + s.length` pushes exactly the encoding of `Expr.eval` and
continues.  Existential budgets are honest here: a closed-form bound
(step count as a function of the program) is future work, and the
monotonicity lemmas above are what let budgets compose. -/

private theorem exec_single_push {m : Nat} {env : List Value}
    {v : Value} {i : Instr} {s : List Value}
    (hstep : step (m + s.length) env i s = .ok (v :: s)) :
    ∃ fuel', exec (m + s.length) env 1 [i] s = .cont (v :: s) fuel' :=
  ⟨0, by show (match step (m + s.length) env i s with
               | .error t => Outcome.trap t
               | .ok s' => exec (m + s.length) env 0 [] s') = _
         simp [hstep, exec_nil]⟩


/-- Composition of two compiled blocks, each pushing a fixed list of
values onto any stack.  Budgets (fuel, stack-bound slack) compose via
the monotonicity lemmas. -/
theorem compose_blocks {vals : List Value} {code₁ code₂ : List Instr}
    {vs₁ vs₂ : List Value}
    (h₁ : ∃ m f, ∀ s : List Value, ∃ f',
      exec (m + s.length) vals f code₁ s = .cont (vs₁ ++ s) f')
    (h₂ : ∃ m f, ∀ s : List Value, ∃ f',
      exec (m + s.length) vals f code₂ s = .cont (vs₂ ++ s) f') :
    ∃ m f, ∀ s : List Value, ∃ f',
      exec (m + s.length) vals f (code₁ ++ code₂) s =
        .cont ((vs₂ ++ vs₁) ++ s) f' := by
  obtain ⟨m₁, f₁, H₁⟩ := h₁
  obtain ⟨m₂, f₂, H₂⟩ := h₂
  refine ⟨max m₁ (m₂ + vs₁.length), f₁ + (f₂ + 1), fun s => ?_⟩
  obtain ⟨f₁', e₁⟩ := H₁ s
  obtain ⟨f₂', e₂⟩ := H₂ (vs₁ ++ s)
  -- lift both executions to the common stack bound
  have e₁' := exec_maxStack_mono f₁ code₁ s (vs₁ ++ s) f₁'
    (m := m₁ + s.length) (m' := max m₁ (m₂ + vs₁.length) + s.length)
    (by omega) (by omega) e₁
  have e₁'' := exec_fuel_mono _ vals f₁ code₁ s (vs₁ ++ s) f₁' (f₂ + 1) e₁'
  have e₂' := exec_maxStack_mono f₂ code₂ (vs₁ ++ s) (vs₂ ++ (vs₁ ++ s)) f₂'
    (m := m₂ + (vs₁ ++ s).length)
    (m' := max m₁ (m₂ + vs₁.length) + s.length)
    (by simp [List.length_append]; omega)
    (by omega) e₂
  have e₂'' := exec_fuel_mono _ vals f₂ code₂ (vs₁ ++ s)
    (vs₂ ++ (vs₁ ++ s)) f₂' (f₁' + 1) e₂'
  refine ⟨f₂' + (f₁' + 1), ?_⟩
  rw [exec_append _ vals (f₁ + (f₂ + 1)) code₁ code₂ s, e₁'']
  show exec (max m₁ (m₂ + vs₁.length) + s.length) vals (f₁' + (f₂ + 1))
      code₂ (vs₁ ++ s) = _
  have hfuel : f₁' + (f₂ + 1) = f₂ + (f₁' + 1) := by omega
  rw [hfuel]
  rw [e₂'']
  rw [List.append_assoc]

/-- Append a final instruction that consumes the pushed values. -/
theorem compose_instr {vals : List Value} {code : List Instr}
    {vs : List Value} {i : Instr} {v : Value}
    (h : ∃ m f, ∀ s : List Value, ∃ f',
      exec (m + s.length) vals f code s = .cont (vs ++ s) f')
    (hstep : ∀ (m : Nat) (s : List Value),
      step m vals i (vs ++ s) = .ok (v :: s)) :
    ∃ m f, ∀ s : List Value, ∃ f',
      exec (m + s.length) vals f (code ++ [i]) s = .cont (v :: s) f' := by
  obtain ⟨m, f, H⟩ := h
  refine ⟨m, f + 1, fun s => ?_⟩
  obtain ⟨f', e⟩ := H s
  have e' := exec_fuel_mono _ vals f code s (vs ++ s) f' 1 e
  refine ⟨f', ?_⟩
  rw [exec_append _ vals (f + 1) code [i] s, e']
  show exec (m + s.length) vals (f' + 1) [i] (vs ++ s) = .cont (v :: s) f'
  show (match step (m + s.length) vals i (vs ++ s) with
        | .error t => Outcome.trap t
        | .ok s' => exec (m + s.length) vals f' [] s') = _
  rw [hstep]
  simp [exec_nil]

/-- Successful compilation implies a first-order result type. -/
theorem compile_firstOrder {Γ : List Ty} {τ : Ty} {e : Expr Γ τ}
    {code : List Instr} (h : compile e = some code) :
    firstOrder τ = true := by
  induction e generalizing code with
  | litNat n => rfl
  | litInt n => rfl
  | litBool b => rfl
  | var x =>
      simp only [compile] at h
      split at h
      · assumption
      · simp at h
  | lam body ih => simp [compile] at h
  | app f a ihf iha => simp [compile] at h
  | ite c t e ihc iht ihe =>
      simp only [compile] at h
      cases ht : compile t with
      | none => simp [ht] at h
      | some ct => exact iht ht
  | add a b iha ihb => rfl
  | sub a b iha ihb => rfl
  | mul a b iha ihb => rfl
  | lt a b iha ihb => rfl
  | eqNat a b iha ihb => rfl
  | «repeat» count stepE init ihc ihs ihi => simp [compile] at h

theorem compile_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List Instr} {val : Value}
    (henv : envValues env = some vals)
    (hcomp : compile e = some code)
    (hval : valueOf τ (e.eval env) = some val) :
    ∃ m fuel, ∀ s : List Value, ∃ fuel',
      exec (m + s.length) vals fuel code s = .cont (val :: s) fuel' := by
  induction e generalizing vals code val with
  | litNat n =>
      simp only [compile] at hcomp
      injection hcomp with hcomp; subst hcomp
      simp only [Expr.eval, valueOf] at hval
      injection hval with hval; subst hval
      refine ⟨1, 1, fun s => ?_⟩
      apply exec_single_push
      simp [step]
  | litInt n =>
      simp only [compile] at hcomp
      injection hcomp with hcomp; subst hcomp
      simp only [Expr.eval, valueOf] at hval
      injection hval with hval; subst hval
      refine ⟨1, 1, fun s => ?_⟩
      apply exec_single_push
      simp [step]
  | litBool b =>
      simp only [compile] at hcomp
      injection hcomp with hcomp; subst hcomp
      simp only [Expr.eval, valueOf] at hval
      injection hval with hval; subst hval
      refine ⟨1, 1, fun s => ?_⟩
      apply exec_single_push
      simp [step]
  | var x =>
      simp only [compile] at hcomp
      split at hcomp
      · injection hcomp with hcomp; subst hcomp
        refine ⟨1, 1, fun s => ?_⟩
        apply exec_single_push
        simp [step, envValues_lookup x env henv hval]
      · simp at hcomp
  | lam body ih => simp [compile] at hcomp
  | app f a ihf iha => simp [compile] at hcomp
  | ite c t e ihc iht ihe =>
      simp only [compile] at hcomp
      cases hc : compile c with
      | none => simp [hc] at hcomp
      | some cc =>
      cases ht : compile t with
      | none => simp [hc, ht] at hcomp
      | some ct =>
      cases he : compile e with
      | none => simp [hc, ht, he] at hcomp
      | some ce =>
      rw [hc, ht, he] at hcomp
      injection hcomp with hcomp; subst hcomp
      obtain ⟨vt, hvt⟩ :=
        valueOf_some_of_firstOrder (compile_firstOrder ht) (t.eval env)
      obtain ⟨ve, hve⟩ :=
        valueOf_some_of_firstOrder (compile_firstOrder he) (e.eval env)
      have hval' : val = (if c.eval env then vt else ve) := by
        have hv := hval
        simp only [Expr.eval] at hv
        cases hcval : c.eval env <;> simp [hcval, hvt, hve] at hv ⊢
        · exact hv.symm
        · exact hv.symm
      subst hval'
      have h1 := ihc env henv hc (val := .bool (c.eval env)) rfl
      have h2 := iht env henv ht hvt
      have h3 := ihe env henv he hve
      exact compose_instr (i := .select)
        (vs := [ve, vt, .bool (c.eval env)])
        (v := if c.eval env then vt else ve)
        (compose_blocks (vs₁ := [vt, .bool (c.eval env)]) (vs₂ := [ve])
          (compose_blocks (vs₁ := [.bool (c.eval env)]) (vs₂ := [vt]) h1 h2)
          h3) (fun m s => rfl)
  | add a b iha ihb =>
      simp only [compile] at hcomp
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      have hval' : val = .int (a.eval env + b.eval env) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb (val := .int (b.eval env)) rfl
      refine compose_instr (i := .add)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks (vs₁ := [.int (a.eval env)])
          (vs₂ := [.int (b.eval env)]) h1 h2) ?_
      intro m s
      rfl
  | sub a b iha ihb =>
      simp only [compile] at hcomp
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      have hval' : val = .int (a.eval env - b.eval env) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb (val := .int (b.eval env)) rfl
      refine compose_instr (i := .sub)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks (vs₁ := [.int (a.eval env)])
          (vs₂ := [.int (b.eval env)]) h1 h2) ?_
      intro m s
      rfl
  | mul a b iha ihb =>
      simp only [compile] at hcomp
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      have hval' : val = .int (a.eval env * b.eval env) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb (val := .int (b.eval env)) rfl
      refine compose_instr (i := .mul)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks (vs₁ := [.int (a.eval env)])
          (vs₂ := [.int (b.eval env)]) h1 h2) ?_
      intro m s
      rfl
  | lt a b iha ihb =>
      simp only [compile] at hcomp
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      have hval' : val = .bool (decide (a.eval env < b.eval env)) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb (val := .int (b.eval env)) rfl
      refine compose_instr (i := .lt)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks (vs₁ := [.int (a.eval env)])
          (vs₂ := [.int (b.eval env)]) h1 h2) ?_
      intro m s
      rfl
  | eqNat a b iha ihb =>
      simp only [compile] at hcomp
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      have hval' : val = .bool (decide (a.eval env = b.eval env)) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha (val := .nat (a.eval env)) rfl
      have h2 := ihb env henv hb (val := .nat (b.eval env)) rfl
      refine compose_instr (i := .eqNat)
        (vs := [.nat (b.eval env), .nat (a.eval env)])
        (compose_blocks (vs₁ := [.nat (a.eval env)])
          (vs₂ := [.nat (b.eval env)]) h1 h2) ?_
      intro m s
      rfl
  | «repeat» count stepE init ihc ihs ihi => simp [compile] at hcomp

/-! ## Closed-form resource budget (M2, second slice)

First slice left budgets existential ("some fuel and stack bound
suffice").  A Proof Gate cannot approve a program on an existential:
it needs the budget as a computable function of the program, before
execution.  This section provides it for the compiled fragment:

- fuel budget is exactly the compiled code length (every instruction
  costs one step, and `exec_fuel_exact` shows no continuing execution
  can use fewer: fuel below code length never reaches `cont`);
- stack budget is `stackDepth`, a structural function of the source
  expression mirroring `compile`.

`compile_budget_correct` then states semantic preservation with both
budgets closed-form: execution with exactly `code.length` fuel and
stack bound `stackDepth + s.length` pushes the value encoding and
leaves zero fuel.  Stack budget is sufficient, not claimed minimal;
fuel budget is exact and minimal.  `repeat`/`lam`/`app` still have
no budget (`none`), because they still do not compile: a dynamic
loop count would make the fuel budget value-dependent, which is
exactly why loops are not in this slice. -/

/-- Exact fuel accounting: a continuing execution consumed exactly
one fuel per instruction. -/
theorem exec_fuel_exact (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (fuel' : Nat),
    exec maxStack env fuel code s = .cont s' fuel' →
    fuel = code.length + fuel' := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          rw [exec_nil] at h
          injection h with _ h2
          simp [h2]
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro code s s' fuel' h
      cases code with
      | nil =>
          rw [exec_nil] at h
          injection h with _ h2
          simp [h2]
      | cons i code =>
          simp only [exec] at h
          cases hstep : step maxStack env i s with
          | error t => simp [hstep] at h
          | ok s'' =>
              simp only [hstep] at h
              have := ih code s'' s' fuel' h
              simp [List.length_cons]
              omega

/-- Fuel below the code length can never reach `cont`: the fuel
budget `code.length` is minimal, not just sufficient. -/
theorem exec_fuel_minimal (maxStack : Nat) (env : List Value)
    {fuel : Nat} {code : List Instr} {s s' : List Value} {fuel' : Nat}
    (h : exec maxStack env fuel code s = .cont s' fuel') :
    code.length ≤ fuel := by
  have := exec_fuel_exact maxStack env fuel code s s' fuel' h
  omega

/-- Stack-depth budget of a source expression, mirroring `compile`:
`none` exactly where compilation is not yet supported.  For a binary
operation the right operand runs with the left result already on the
stack, hence `db + 1`; for `ite` the else branch runs with condition
and then-value on the stack, hence `de + 2`. -/
def stackDepth : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Option Nat
  | _, _, .litNat _ => some 1
  | _, _, .litInt _ => some 1
  | _, _, .litBool _ => some 1
  | _, τ, .var _ => if firstOrder τ then some 1 else none
  | _, _, .lam _ => none
  | _, _, .app _ _ => none
  | _, _, .ite c t e =>
      match stackDepth c, stackDepth t, stackDepth e with
      | some dc, some dt, some de => some (max dc (max (dt + 1) (de + 2)))
      | _, _, _ => none
  | _, _, .add a b =>
      match stackDepth a, stackDepth b with
      | some da, some db => some (max da (db + 1))
      | _, _ => none
  | _, _, .sub a b =>
      match stackDepth a, stackDepth b with
      | some da, some db => some (max da (db + 1))
      | _, _ => none
  | _, _, .mul a b =>
      match stackDepth a, stackDepth b with
      | some da, some db => some (max da (db + 1))
      | _, _ => none
  | _, _, .lt a b =>
      match stackDepth a, stackDepth b with
      | some da, some db => some (max da (db + 1))
      | _, _ => none
  | _, _, .eqNat a b =>
      match stackDepth a, stackDepth b with
      | some da, some db => some (max da (db + 1))
      | _, _ => none
  | _, _, .repeat _ _ _ => none

/-- The closed-form budget of a program: `(fuel, stack slack)`, or
`none` if the program is outside the compiled fragment.  This is
the function a Proof Gate evaluates before admitting a program. -/
def budget {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) : Option (Nat × Nat) :=
  match compile e, stackDepth e with
  | some code, some d => some (code.length, d)
  | _, _ => none

/-- Exact-budget composition of two blocks: budgets add for fuel;
the second block's stack slack is offset by the values the first
block leaves on the stack.  Any larger common bound `M` also works
(by `exec_maxStack_mono`), which is what `max` in `stackDepth`
relies on. -/
theorem compose_blocks_exact {vals : List Value} {code₁ code₂ : List Instr}
    {vs₁ vs₂ : List Value} {m₁ m₂ f₁ f₂ M : Nat}
    (hM₁ : m₁ ≤ M) (hM₂ : m₂ + vs₁.length ≤ M)
    (h₁ : ∀ s : List Value,
      exec (m₁ + s.length) vals f₁ code₁ s = .cont (vs₁ ++ s) 0)
    (h₂ : ∀ s : List Value,
      exec (m₂ + s.length) vals f₂ code₂ s = .cont (vs₂ ++ s) 0) :
    ∀ s : List Value,
      exec (M + s.length) vals (f₁ + f₂) (code₁ ++ code₂) s =
        .cont ((vs₂ ++ vs₁) ++ s) 0 := by
  intro s
  have e₁ := exec_maxStack_mono f₁ code₁ s (vs₁ ++ s) 0
    (m := m₁ + s.length) (m' := M + s.length)
    (by omega) (by omega) (h₁ s)
  have e₁' := exec_fuel_mono _ vals f₁ code₁ s (vs₁ ++ s) 0 f₂ e₁
  have e₂ := exec_maxStack_mono f₂ code₂ (vs₁ ++ s) (vs₂ ++ (vs₁ ++ s)) 0
    (m := m₂ + (vs₁ ++ s).length) (m' := M + s.length)
    (by simp [List.length_append]; omega) (by omega) (h₂ (vs₁ ++ s))
  rw [exec_append _ vals (f₁ + f₂) code₁ code₂ s]
  simp only [Nat.zero_add] at e₁'
  rw [e₁']
  show exec (M + s.length) vals f₂ code₂ (vs₁ ++ s) = _
  rw [e₂, List.append_assoc]

/-- Exact-budget append of a final consuming instruction. -/
theorem compose_instr_exact {vals : List Value} {code : List Instr}
    {vs : List Value} {i : Instr} {v : Value} {m f : Nat}
    (h : ∀ s : List Value,
      exec (m + s.length) vals f code s = .cont (vs ++ s) 0)
    (hstep : ∀ (m' : Nat) (s : List Value),
      step m' vals i (vs ++ s) = .ok (v :: s)) :
    ∀ s : List Value,
      exec (m + s.length) vals (f + 1) (code ++ [i]) s =
        .cont (v :: s) 0 := by
  intro s
  have e' := exec_fuel_mono _ vals f code s (vs ++ s) 0 1 (h s)
  rw [exec_append _ vals (f + 1) code [i] s]
  simp only [Nat.zero_add] at e'
  rw [e']
  show (match step (m + s.length) vals i (vs ++ s) with
        | .error t => Outcome.trap t
        | .ok s' => exec (m + s.length) vals 0 [] s') = _
  rw [hstep]
  simp [exec_nil]

/-- Semantic preservation with closed-form budgets: exactly
`code.length` fuel (minimal, by `exec_fuel_minimal`) and stack
bound `stackDepth + s.length` (sufficient; minimality not claimed)
push the encoding of `Expr.eval` and leave zero fuel. -/
theorem compile_budget_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List Instr}
    {val : Value} {d : Nat}
    (henv : envValues env = some vals)
    (hcomp : compile e = some code)
    (hdepth : stackDepth e = some d)
    (hval : valueOf τ (e.eval env) = some val) :
    ∀ s : List Value,
      exec (d + s.length) vals code.length code s = .cont (val :: s) 0 := by
  induction e generalizing vals code val d with
  | litNat n =>
      simp only [compile] at hcomp
      injection hcomp with hcomp; subst hcomp
      simp only [stackDepth] at hdepth
      injection hdepth with hdepth; subst hdepth
      simp only [Expr.eval, valueOf] at hval
      injection hval with hval; subst hval
      intro s
      show (match step (1 + s.length) vals (.pushNat n) s with
            | .error t => Outcome.trap t
            | .ok s' => exec (1 + s.length) vals 0 [] s') = _
      simp [step, exec_nil]
  | litInt n =>
      simp only [compile] at hcomp
      injection hcomp with hcomp; subst hcomp
      simp only [stackDepth] at hdepth
      injection hdepth with hdepth; subst hdepth
      simp only [Expr.eval, valueOf] at hval
      injection hval with hval; subst hval
      intro s
      show (match step (1 + s.length) vals (.pushInt n) s with
            | .error t => Outcome.trap t
            | .ok s' => exec (1 + s.length) vals 0 [] s') = _
      simp [step, exec_nil]
  | litBool b =>
      simp only [compile] at hcomp
      injection hcomp with hcomp; subst hcomp
      simp only [stackDepth] at hdepth
      injection hdepth with hdepth; subst hdepth
      simp only [Expr.eval, valueOf] at hval
      injection hval with hval; subst hval
      intro s
      show (match step (1 + s.length) vals (.pushBool b) s with
            | .error t => Outcome.trap t
            | .ok s' => exec (1 + s.length) vals 0 [] s') = _
      simp [step, exec_nil]
  | var x =>
      simp only [compile] at hcomp
      simp only [stackDepth] at hdepth
      split at hcomp
      · injection hcomp with hcomp; subst hcomp
        split at hdepth
        · injection hdepth with hdepth; subst hdepth
          intro s
          show (match step (1 + s.length) vals (.load x.index) s with
                | .error t => Outcome.trap t
                | .ok s' => exec (1 + s.length) vals 0 [] s') = _
          simp [step, envValues_lookup x env henv hval, exec_nil]
        · contradiction
      · simp at hcomp
  | lam body ih => simp [compile] at hcomp
  | app f a ihf iha => simp [compile] at hcomp
  | ite c t e ihc iht ihe =>
      simp only [compile] at hcomp
      simp only [stackDepth] at hdepth
      cases hc : compile c with
      | none => simp [hc] at hcomp
      | some cc =>
      cases ht : compile t with
      | none => simp [hc, ht] at hcomp
      | some ct =>
      cases he : compile e with
      | none => simp [hc, ht, he] at hcomp
      | some ce =>
      cases hdc : stackDepth c with
      | none => simp [hdc] at hdepth
      | some dc =>
      cases hdt : stackDepth t with
      | none => simp [hdc, hdt] at hdepth
      | some dt =>
      cases hde : stackDepth e with
      | none => simp [hdc, hdt, hde] at hdepth
      | some de =>
      rw [hc, ht, he] at hcomp
      injection hcomp with hcomp; subst hcomp
      rw [hdc, hdt, hde] at hdepth
      injection hdepth with hdepth; subst hdepth
      obtain ⟨vt, hvt⟩ :=
        valueOf_some_of_firstOrder (compile_firstOrder ht) (t.eval env)
      obtain ⟨ve, hve⟩ :=
        valueOf_some_of_firstOrder (compile_firstOrder he) (e.eval env)
      have hval' : val = (if c.eval env then vt else ve) := by
        have hv := hval
        simp only [Expr.eval] at hv
        cases hcval : c.eval env <;> simp [hcval, hvt, hve] at hv ⊢
        · exact hv.symm
        · exact hv.symm
      subst hval'
      have h1 := ihc env henv hc hdc (val := .bool (c.eval env)) rfl
      have h2 := iht env henv ht hdt hvt
      have h3 := ihe env henv he hde hve
      simp only [List.length_append, List.length_singleton]
      exact compose_instr_exact (i := .select)
        (vs := [ve, vt, .bool (c.eval env)])
        (v := if c.eval env then vt else ve)
        (compose_blocks_exact
          (vs₁ := [vt, .bool (c.eval env)]) (vs₂ := [ve])
          (M := max dc (max (dt + 1) (de + 2)))
          (by omega) (by simp; omega)
          (compose_blocks_exact
            (vs₁ := [.bool (c.eval env)]) (vs₂ := [vt])
            (M := max dc (max (dt + 1) (de + 2)))
            (by omega) (by simp; omega) h1 h2)
          h3) (fun m' s => rfl)
  | add a b iha ihb =>
      simp only [compile] at hcomp
      simp only [stackDepth] at hdepth
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      cases hda : stackDepth a with
      | none => simp [hda] at hdepth
      | some da =>
      cases hdb : stackDepth b with
      | none => simp [hda, hdb] at hdepth
      | some db =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      rw [hda, hdb] at hdepth
      injection hdepth with hdepth; subst hdepth
      have hval' : val = .int (a.eval env + b.eval env) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha hda (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb hdb (val := .int (b.eval env)) rfl
      simp only [List.length_append, List.length_singleton]
      exact compose_instr_exact (i := .add)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks_exact
          (vs₁ := [.int (a.eval env)]) (vs₂ := [.int (b.eval env)])
          (M := max da (db + 1)) (by omega) (by simp; omega) h1 h2)
        (fun m' s => rfl)
  | sub a b iha ihb =>
      simp only [compile] at hcomp
      simp only [stackDepth] at hdepth
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      cases hda : stackDepth a with
      | none => simp [hda] at hdepth
      | some da =>
      cases hdb : stackDepth b with
      | none => simp [hda, hdb] at hdepth
      | some db =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      rw [hda, hdb] at hdepth
      injection hdepth with hdepth; subst hdepth
      have hval' : val = .int (a.eval env - b.eval env) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha hda (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb hdb (val := .int (b.eval env)) rfl
      simp only [List.length_append, List.length_singleton]
      exact compose_instr_exact (i := .sub)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks_exact
          (vs₁ := [.int (a.eval env)]) (vs₂ := [.int (b.eval env)])
          (M := max da (db + 1)) (by omega) (by simp; omega) h1 h2)
        (fun m' s => rfl)
  | mul a b iha ihb =>
      simp only [compile] at hcomp
      simp only [stackDepth] at hdepth
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      cases hda : stackDepth a with
      | none => simp [hda] at hdepth
      | some da =>
      cases hdb : stackDepth b with
      | none => simp [hda, hdb] at hdepth
      | some db =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      rw [hda, hdb] at hdepth
      injection hdepth with hdepth; subst hdepth
      have hval' : val = .int (a.eval env * b.eval env) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha hda (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb hdb (val := .int (b.eval env)) rfl
      simp only [List.length_append, List.length_singleton]
      exact compose_instr_exact (i := .mul)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks_exact
          (vs₁ := [.int (a.eval env)]) (vs₂ := [.int (b.eval env)])
          (M := max da (db + 1)) (by omega) (by simp; omega) h1 h2)
        (fun m' s => rfl)
  | lt a b iha ihb =>
      simp only [compile] at hcomp
      simp only [stackDepth] at hdepth
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      cases hda : stackDepth a with
      | none => simp [hda] at hdepth
      | some da =>
      cases hdb : stackDepth b with
      | none => simp [hda, hdb] at hdepth
      | some db =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      rw [hda, hdb] at hdepth
      injection hdepth with hdepth; subst hdepth
      have hval' : val = .bool (decide (a.eval env < b.eval env)) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha hda (val := .int (a.eval env)) rfl
      have h2 := ihb env henv hb hdb (val := .int (b.eval env)) rfl
      simp only [List.length_append, List.length_singleton]
      exact compose_instr_exact (i := .lt)
        (vs := [.int (b.eval env), .int (a.eval env)])
        (compose_blocks_exact
          (vs₁ := [.int (a.eval env)]) (vs₂ := [.int (b.eval env)])
          (M := max da (db + 1)) (by omega) (by simp; omega) h1 h2)
        (fun m' s => rfl)
  | eqNat a b iha ihb =>
      simp only [compile] at hcomp
      simp only [stackDepth] at hdepth
      cases ha : compile a with
      | none => simp [ha] at hcomp
      | some ca =>
      cases hb : compile b with
      | none => simp [ha, hb] at hcomp
      | some cb =>
      cases hda : stackDepth a with
      | none => simp [hda] at hdepth
      | some da =>
      cases hdb : stackDepth b with
      | none => simp [hda, hdb] at hdepth
      | some db =>
      rw [ha, hb] at hcomp
      injection hcomp with hcomp; subst hcomp
      rw [hda, hdb] at hdepth
      injection hdepth with hdepth; subst hdepth
      have hval' : val = .bool (decide (a.eval env = b.eval env)) := by
        have hv := hval
        simp only [Expr.eval, valueOf] at hv
        injection hv with hv
        exact hv.symm
      subst hval'
      have h1 := iha env henv ha hda (val := .nat (a.eval env)) rfl
      have h2 := ihb env henv hb hdb (val := .nat (b.eval env)) rfl
      simp only [List.length_append, List.length_singleton]
      exact compose_instr_exact (i := .eqNat)
        (vs := [.nat (b.eval env), .nat (a.eval env)])
        (compose_blocks_exact
          (vs₁ := [.nat (a.eval env)]) (vs₂ := [.nat (b.eval env)])
          (M := max da (db + 1)) (by omega) (by simp; omega) h1 h2)
        (fun m' s => rfl)
  | «repeat» count stepE init ihc ihs ihi => simp [compile] at hcomp

/-- Budget form of semantic preservation, as a Proof Gate consumes
it: if `budget e = some (fuel, d)` then running the compiled code
with exactly that fuel and stack bound `d` (empty initial stack)
yields the encoding of `Expr.eval`. -/
theorem budget_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {val : Value} {fuel d : Nat}
    (henv : envValues env = some vals)
    (hbudget : budget e = some (fuel, d))
    (hval : valueOf τ (e.eval env) = some val) :
    ∃ code, compile e = some code ∧
      exec d vals fuel code [] = .cont [val] 0 := by
  simp only [budget] at hbudget
  cases hc : compile e with
  | none => simp [hc] at hbudget
  | some code =>
  cases hd : stackDepth e with
  | none => simp [hc, hd] at hbudget
  | some d' =>
  simp only [hc, hd] at hbudget
  injection hbudget with hbudget
  obtain ⟨rfl, rfl⟩ := hbudget
  exact ⟨code, rfl, by
    have h := compile_budget_correct e env henv hc hd hval []
    simpa using h⟩

/-- Budget of (1 + 2) * 3: 5 instructions, stack slack 2. -/
example :
    budget ((.mul (.add (.litInt 1) (.litInt 2))
      (.litInt 3)) : Expr [] .int) = some (5, 2) := rfl

/-- No budget outside the compiled fragment: explicit `none`. -/
example :
    budget ((.repeat (.litNat 3) (.lam (.var .zero))
      (.litInt 0)) : Expr [] .int) = none := rfl

#print axioms exec_fuel_exact
#print axioms compile_budget_correct
#print axioms budget_correct

/-! ## Examples (checked by `rfl` at build time) -/

/-- (1 + 2) * 3 compiles and runs to 9 within bounds. -/
example :
    (compile ((.mul (.add (.litInt 1) (.litInt 2))
      (.litInt 3)) : Expr [] .int)).map (run 8 100 []) =
      some (.inl (.ok (.int 9))) := rfl

/-- Conditional: if 1 < 2 then 10 else 20 = 10. -/
example :
    (compile ((.ite (.lt (.litInt 1) (.litInt 2))
      (.litInt 10) (.litInt 20)) : Expr [] .int)).map (run 8 100 []) =
      some (.inl (.ok (.int 10))) := rfl

/-- Step bound is enforced: 2 fuel cannot run 3 instructions. -/
example : run 8 2 [] [.pushInt 1, .pushInt 2, .add] = .inr () := rfl

/-- Stack bound is enforced: second push traps at maxStack = 1. -/
example :
    run 1 100 [] [.pushInt 1, .pushInt 2] =
      .inl (.error .stackOverflow) := rfl

/-- Ill-typed bytecode traps instead of producing a value. -/
example :
    run 8 100 [] [.pushInt 1, .pushBool true, .add] =
      .inl (.error .typeMismatch) := rfl

/-- Unbound environment slot traps. -/
example : run 8 100 [] [.load 0] = .inl (.error .unboundVar) := rfl

/-- Functions are not compiled yet: explicit `none`, not a stub. -/
example : compile ((.lam (.litInt 1)) : Expr [] (.arrow .int .int)) = none := rfl

#print axioms compile_correct
#print axioms exec_stack_bound
#print axioms exec_fuel_le

end AxiomVM
