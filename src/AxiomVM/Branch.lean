import AxiomVM.VM

/-!
# AxiomVM branching (lane 5): one-branch `ite` via forward jumps

`AxiomVM.compile` compiles `ite` by evaluating the condition and *both*
branches, then `select`ing (see `spec/VM.md`).  That is only sound while
every branch is pure, total and effect-free, and it makes VM fuel depend
on the untaken branch (review in quest thread 11, seq 10).  `spec/VM.md`
requires moving to jumps before effects enter the language.

This module adds that jump-based execution *next to* the existing VM.
Nothing in `AxiomVM.VM`, `AxiomVM.Encoding` or `AxiomVM.Kernel` changes,
and the kernel does not use this executor yet: switching it over is a
trust-boundary change and is left to a proposal in the quest thread.

Design (Complexity Budget):
- `BInstr` = the existing straight-line `Instr` (via `op`, same `step`)
  plus two *forward, relative* jumps: `jmp k` skips the next `k`
  instructions, `jmpIfFalse k` pops a bool and skips `k` if it is false.
  There are no backward jumps, so `bexec` stays total by structural
  recursion on fuel and no loop can be formed by jumping.
- every executed instruction (including a jump) costs exactly one unit
  of fuel; skipped instructions cost nothing.
- a jump past the end of the remaining code traps with `badJump`; the
  bound is checked before the condition is inspected, so a malformed
  `jmpIfFalse` traps on both paths.

Proved here (no `sorry`, no added axioms; audited by `scripts/verify.sh`):
- `bexec_append`: for code whose jumps stay inside it (`Contained`),
  execution of `p ++ r` is execution of `p` followed by `r`;
- `bcompile_spec`: for the compiled first-order fragment,
  (1) the code is `Contained`;
  (2) every *continuing* execution, under any fuel and any stack bound,
      pushes exactly the encoding of `Expr.eval` and consumed exactly
      `bcost e env` fuel (so less fuel can never continue);
  (3) with stack room `bdepth e` and fuel `bcost e env + f`, execution
      continues with the value pushed and exactly `f` fuel left;
- `bcompile_correct`: semantic preservation in front of arbitrary
  following code;
- `ite_untaken_else` / `ite_untaken_then`: if the condition evaluates to
  `true`, replacing the else branch by *any* other compilable expression
  leaves the outcome unchanged for *every* fuel, stack bound and initial
  stack (trap, out-of-fuel and remaining fuel included), and dually for
  the then branch when the condition is `false`;
- `bexec_fuel_le`, `bexec_stack_bound`: remaining fuel never exceeds the
  initial fuel; a continuing execution never exceeds the stack bound.

`bcost` is the fuel of the path actually taken, so it depends on the
environment (the condition's value).  It is an exact VM instruction
count, a different unit from the source-level depth fuel of
`AxiomLang.evalFuel`; no conversion between the two is claimed here.

Not done (stated plainly): `lam`/`app`/`repeat` are still not compiled
(`bcompile` returns `none`, as `compile` does); no binary encoding of
`BInstr`; the kernel still runs the `select` VM.
-/

namespace AxiomVM

open AxiomLang

/-- Instructions of the branching VM: the straight-line instructions of
`AxiomVM.Instr` plus forward relative jumps. -/
inductive BInstr where
  /-- A straight-line instruction, executed by `AxiomVM.step`. -/
  | op (i : Instr)
  /-- Skip the next `k` instructions unconditionally. -/
  | jmp (k : Nat)
  /-- Pop a bool; if it is `false`, skip the next `k` instructions. -/
  | jmpIfFalse (k : Nat)
deriving DecidableEq, Repr

inductive BTrap where
  | vm (t : Trap)
  /-- A jump whose target lies beyond the end of the code. -/
  | badJump
deriving DecidableEq, Repr

inductive BOutcome where
  | cont (stack : List Value) (fuel : Nat)
  | trap (t : BTrap)
  | outOfFuel
deriving DecidableEq, Repr

/-- Sequencing of outcomes: run the continuation only if the first part
continued. -/
def BOutcome.andThen : BOutcome → (List Value → Nat → BOutcome) → BOutcome
  | .cont s f, k => k s f
  | .trap t, _ => .trap t
  | .outOfFuel, _ => .outOfFuel

/-- Execute branching code with a step bound (`fuel`) and a stack bound
(`maxStack`).  Total by structural recursion on fuel; jumps only move
forward. -/
def bexec (maxStack : Nat) (env : List Value) :
    Nat → List BInstr → List Value → BOutcome
  | fuel, [], s => .cont s fuel
  | 0, _ :: _, _ => .outOfFuel
  | fuel + 1, .op i :: code, s =>
      match step maxStack env i s with
      | .error t => .trap (.vm t)
      | .ok s' => bexec maxStack env fuel code s'
  | fuel + 1, .jmp k :: code, s =>
      if k ≤ code.length then bexec maxStack env fuel (code.drop k) s
      else .trap .badJump
  | fuel + 1, .jmpIfFalse k :: code, s =>
      if k ≤ code.length then
        match s with
        | .bool true :: s' => bexec maxStack env fuel code s'
        | .bool false :: s' => bexec maxStack env fuel (code.drop k) s'
        | _ :: _ => .trap (.vm .typeMismatch)
        | [] => .trap (.vm .stackUnderflow)
      else .trap .badJump

/-- Top-level run: empty initial stack, exactly one result value. -/
def brun (maxStack fuel : Nat) (env : List Value) (code : List BInstr) :
    BOutcome :=
  match bexec maxStack env fuel code [] with
  | .cont [v] f => .cont [v] f
  | .cont _ _ => .trap (.vm .badFinalStack)
  | o => o

/-- Every jump lands inside the code (or exactly at its end). -/
def Contained : List BInstr → Bool
  | [] => true
  | .op _ :: p => Contained p
  | .jmp k :: p => decide (k ≤ p.length) && Contained p
  | .jmpIfFalse k :: p => decide (k ≤ p.length) && Contained p

/-! ## Structural lemmas -/

theorem andThen_eq_cont {o : BOutcome} {k : List Value → Nat → BOutcome}
    {s' : List Value} {f' : Nat} (h : o.andThen k = .cont s' f') :
    ∃ s₁ f₁, o = .cont s₁ f₁ ∧ k s₁ f₁ = .cont s' f' := by
  cases o with
  | cont s f => exact ⟨s, f, rfl, h⟩
  | trap t => simp [BOutcome.andThen] at h
  | outOfFuel => simp [BOutcome.andThen] at h

theorem contained_tail {i : BInstr} {p : List BInstr}
    (h : Contained (i :: p) = true) : Contained p = true := by
  cases i <;> simp_all [Contained]

theorem contained_drop : ∀ (p : List BInstr) (k : Nat),
    Contained p = true → Contained (p.drop k) = true
  | [], _, _ => by simp [Contained]
  | _ :: _, 0, h => by simpa using h
  | _ :: p, k + 1, h => by
      simpa using contained_drop p k (contained_tail h)

theorem contained_append : ∀ (p q : List BInstr),
    Contained p = true → Contained q = true → Contained (p ++ q) = true
  | [], _, _, hq => by simpa using hq
  | .op _ :: p, q, hp, hq => by
      simpa [Contained] using contained_append p q (contained_tail hp) hq
  | .jmp k :: p, q, hp, hq => by
      simp only [Contained, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [List.cons_append, Contained, Bool.and_eq_true,
        decide_eq_true_eq, List.length_append]
      exact ⟨by omega, contained_append p q hp.2 hq⟩
  | .jmpIfFalse k :: p, q, hp, hq => by
      simp only [Contained, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [List.cons_append, Contained, Bool.and_eq_true,
        decide_eq_true_eq, List.length_append]
      exact ⟨by omega, contained_append p q hp.2 hq⟩

/-- Execution of contained code followed by more code decomposes. -/
theorem bexec_append (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (p r : List BInstr) (s : List Value),
      Contained p = true →
      bexec maxStack env fuel (p ++ r) s =
        (bexec maxStack env fuel p s).andThen
          (fun s' f' => bexec maxStack env f' r s')
  | fuel, [], r, s, _ => by simp [bexec, BOutcome.andThen]
  | 0, _ :: _, r, s, _ => by simp [bexec, BOutcome.andThen]
  | fuel + 1, .op i :: p, r, s, h => by
      simp only [List.cons_append, bexec]
      cases step maxStack env i s with
      | error t => rfl
      | ok s' => exact bexec_append maxStack env fuel p r s' (contained_tail h)
  | fuel + 1, .jmp k :: p, r, s, h => by
      have hk : k ≤ p.length := by
        simp only [Contained, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      have hk' : k ≤ p.length + r.length := by omega
      simp only [List.cons_append, bexec, List.length_append, hk', hk,
        ↓reduceIte]
      rw [List.drop_append_of_le_length hk]
      exact bexec_append maxStack env fuel (p.drop k) r s
        (contained_drop p k (contained_tail h))
  | fuel + 1, .jmpIfFalse k :: p, r, s, h => by
      have hk : k ≤ p.length := by
        simp only [Contained, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      have hp := contained_tail h
      have hk' : k ≤ p.length + r.length := by omega
      simp only [List.cons_append, bexec, List.length_append, hk', hk,
        ↓reduceIte]
      match s with
      | .bool true :: s' => exact bexec_append maxStack env fuel p r s' hp
      | .bool false :: s' =>
          rw [List.drop_append_of_le_length hk]
          exact bexec_append maxStack env fuel (p.drop k) r s'
            (contained_drop p k hp)
      | .nat _ :: _ => rfl
      | .int _ :: _ => rfl
      | [] => rfl

/-- Remaining fuel never exceeds the initial fuel. -/
theorem bexec_fuel_le (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List BInstr) (s s' : List Value) (fuel' : Nat),
      bexec maxStack env fuel code s = .cont s' fuel' → fuel' ≤ fuel
  | fuel, [], s, s', fuel', h => by
      simp [bexec] at h; omega
  | 0, _ :: _, _, _, _, h => by simp [bexec] at h
  | fuel + 1, .op i :: code, s, s', fuel', h => by
      simp only [bexec] at h
      cases hs : step maxStack env i s with
      | error t => simp [hs] at h
      | ok s'' =>
          simp only [hs] at h
          have := bexec_fuel_le maxStack env fuel code s'' s' fuel' h
          omega
  | fuel + 1, .jmp k :: code, s, s', fuel', h => by
      simp only [bexec] at h
      split at h
      · have := bexec_fuel_le maxStack env fuel _ s s' fuel' h
        omega
      · simp at h
  | fuel + 1, .jmpIfFalse k :: code, s, s', fuel', h => by
      simp only [bexec] at h
      split at h
      · match s, h with
        | .bool true :: s'', h =>
            have := bexec_fuel_le maxStack env fuel code s'' s' fuel' h
            omega
        | .bool false :: s'', h =>
            have := bexec_fuel_le maxStack env fuel _ s'' s' fuel' h
            omega
        | .nat _ :: _, h => simp at h
        | .int _ :: _, h => simp at h
        | [], h => simp at h
      · simp at h

/-- A continuing execution never exceeds the stack bound. -/
theorem bexec_stack_bound (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List BInstr) (s s' : List Value) (fuel' : Nat),
      s.length ≤ maxStack →
      bexec maxStack env fuel code s = .cont s' fuel' →
      s'.length ≤ maxStack
  | fuel, [], s, s', fuel', hs, h => by
      simp [bexec] at h; obtain ⟨rfl, -⟩ := h; exact hs
  | 0, _ :: _, _, _, _, _, h => by simp [bexec] at h
  | fuel + 1, .op i :: code, s, s', fuel', hs, h => by
      simp only [bexec] at h
      cases hst : step maxStack env i s with
      | error t => simp [hst] at h
      | ok s'' =>
          simp only [hst] at h
          exact bexec_stack_bound maxStack env fuel code s'' s' fuel'
            (step_stack_bound hs hst) h
  | fuel + 1, .jmp k :: code, s, s', fuel', hs, h => by
      simp only [bexec] at h
      split at h
      · exact bexec_stack_bound maxStack env fuel _ s s' fuel' hs h
      · simp at h
  | fuel + 1, .jmpIfFalse k :: code, s, s', fuel', hs, h => by
      simp only [bexec] at h
      split at h
      · match s, hs, h with
        | .bool true :: s'', hs, h =>
            exact bexec_stack_bound maxStack env fuel code s'' s' fuel'
              (by simp at hs; omega) h
        | .bool false :: s'', hs, h =>
            exact bexec_stack_bound maxStack env fuel _ s'' s' fuel'
              (by simp at hs; omega) h
        | .nat _ :: _, _, h => simp at h
        | .int _ :: _, _, h => simp at h
        | [], _, h => simp at h
      · simp at h

/-! ## Compiler with one-branch `ite` -/

/-- Compile the first-order fragment with jumps.  `lam`/`app`/`repeat`
and arrow-typed variables return `none`, exactly as `compile` does. -/
def bcompile : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Option (List BInstr)
  | _, _, .litNat n => some [.op (.pushNat n)]
  | _, _, .litInt n => some [.op (.pushInt n)]
  | _, _, .litBool b => some [.op (.pushBool b)]
  | _, τ, .var x =>
      if firstOrder τ then some [.op (.load x.index)] else none
  | _, _, .lam _ => none
  | _, _, .app _ _ => none
  | _, _, .ite c t e =>
      match bcompile c, bcompile t, bcompile e with
      | some cc, some ct, some ce =>
          some (cc ++ (.jmpIfFalse (ct.length + 1) ::
            (ct ++ (.jmp ce.length :: ce))))
      | _, _, _ => none
  | _, _, .add a b =>
      match bcompile a, bcompile b with
      | some ca, some cb => some (ca ++ (cb ++ [.op .add]))
      | _, _ => none
  | _, _, .sub a b =>
      match bcompile a, bcompile b with
      | some ca, some cb => some (ca ++ (cb ++ [.op .sub]))
      | _, _ => none
  | _, _, .mul a b =>
      match bcompile a, bcompile b with
      | some ca, some cb => some (ca ++ (cb ++ [.op .mul]))
      | _, _ => none
  | _, _, .lt a b =>
      match bcompile a, bcompile b with
      | some ca, some cb => some (ca ++ (cb ++ [.op .lt]))
      | _, _ => none
  | _, _, .eqNat a b =>
      match bcompile a, bcompile b with
      | some ca, some cb => some (ca ++ (cb ++ [.op .eqNat]))
      | _, _ => none
  | _, _, .repeat _ _ _ => none

/-- Exact fuel of the path actually taken (instructions executed).
Depends on the environment through the condition of each `ite`;
the untaken branch contributes nothing. -/
def bcost : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Env Γ → Nat
  | _, _, .litNat _, _ => 1
  | _, _, .litInt _, _ => 1
  | _, _, .litBool _, _ => 1
  | _, _, .var _, _ => 1
  | _, _, .lam _, _ => 0
  | _, _, .app _ _, _ => 0
  | _, _, .ite c t e, env =>
      match c.eval env with
      | true => bcost c env + 1 + (bcost t env + 1)
      | false => bcost c env + 1 + bcost e env
  | _, _, .add a b, env => bcost a env + bcost b env + 1
  | _, _, .sub a b, env => bcost a env + bcost b env + 1
  | _, _, .mul a b, env => bcost a env + bcost b env + 1
  | _, _, .lt a b, env => bcost a env + bcost b env + 1
  | _, _, .eqNat a b, env => bcost a env + bcost b env + 1
  | _, _, .repeat _ _ _, _ => 0

/-- Stack room needed above the initial stack.  With jumps, the
condition's bool is popped before a branch runs, so `ite` needs no
extra slot (the `select` scheme needs condition + both values). -/
def bdepth : {Γ : List Ty} → {τ : Ty} → Expr Γ τ → Nat
  | _, _, .litNat _ => 1
  | _, _, .litInt _ => 1
  | _, _, .litBool _ => 1
  | _, _, .var _ => 1
  | _, _, .lam _ => 0
  | _, _, .app _ _ => 0
  | _, _, .ite c t e => max (bdepth c) (max (bdepth t) (bdepth e))
  | _, _, .add a b => max (bdepth a) (bdepth b + 1)
  | _, _, .sub a b => max (bdepth a) (bdepth b + 1)
  | _, _, .mul a b => max (bdepth a) (bdepth b + 1)
  | _, _, .lt a b => max (bdepth a) (bdepth b + 1)
  | _, _, .eqNat a b => max (bdepth a) (bdepth b + 1)
  | _, _, .repeat _ _ _ => 0

/-- Any continuing execution pushes `v` and consumed exactly `k` fuel,
under every stack bound. -/
def ContSpec (vals : List Value) (code : List BInstr) (v : Value)
    (k : Nat) : Prop :=
  ∀ (maxStack fuel : Nat) (s s' : List Value) (fuel' : Nat),
    bexec maxStack vals fuel code s = .cont s' fuel' →
    s' = v :: s ∧ fuel = k + fuel'

/-- With stack room `d` and fuel `k + f`, execution pushes `v` and
leaves exactly `f`. -/
def RunSpec (vals : List Value) (code : List BInstr) (v : Value)
    (k d : Nat) : Prop :=
  ∀ (maxStack fuel : Nat) (s : List Value), s.length + d ≤ maxStack →
    bexec maxStack vals (k + fuel) code s = .cont (v :: s) fuel

/-! ### Single instructions -/

theorem bexec_op_one {maxStack fuel : Nat} {vals : List Value} {i : Instr}
    {s : List Value} :
    bexec maxStack vals (fuel + 1) [.op i] s =
      match step maxStack vals i s with
      | .error t => .trap (.vm t)
      | .ok s' => .cont s' fuel := by
  cases h : step maxStack vals i s <;> simp [bexec, h]

/-- A pushing instruction: cont spec. -/
theorem push_cont {vals : List Value} {i : Instr} {v : Value}
    (hstep : ∀ maxStack s, step maxStack vals i s = .ok (v :: s) ∨
      step maxStack vals i s = .error .stackOverflow) :
    ContSpec vals [.op i] v 1 := by
  intro maxStack fuel s s' fuel' h
  cases fuel with
  | zero => simp [bexec] at h
  | succ fuel =>
      rw [bexec_op_one] at h
      rcases hstep maxStack s with hs | hs
      · rw [hs] at h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, by omega⟩
      · rw [hs] at h; simp at h

theorem push_run {vals : List Value} {i : Instr} {v : Value}
    (hstep : ∀ maxStack s, s.length < maxStack →
      step maxStack vals i s = .ok (v :: s)) :
    RunSpec vals [.op i] v 1 1 := by
  intro maxStack fuel s hs
  rw [show 1 + fuel = fuel + 1 by omega, bexec_op_one,
    hstep maxStack s (by omega)]

/-! ### Binary operators -/

theorem bin_contained {ca cb : List BInstr} {o : Instr}
    (ha : Contained ca = true) (hb : Contained cb = true) :
    Contained (ca ++ (cb ++ [.op o])) = true :=
  contained_append _ _ ha (contained_append _ _ hb (by rfl))

theorem bin_cont {vals : List Value} {ca cb : List BInstr} {o : Instr}
    {va vb v : Value} {ka kb : Nat}
    (hca : Contained ca = true) (hcb : Contained cb = true)
    (Ha : ContSpec vals ca va ka) (Hb : ContSpec vals cb vb kb)
    (hop : ∀ maxStack s, step maxStack vals o (vb :: va :: s) = .ok (v :: s)) :
    ContSpec vals (ca ++ (cb ++ [.op o])) v (ka + kb + 1) := by
  intro maxStack fuel s s' fuel' h
  rw [bexec_append _ _ _ _ _ _ hca] at h
  obtain ⟨s₁, f₁, h₁, hA⟩ := andThen_eq_cont h
  obtain ⟨rfl, rfl⟩ := Ha _ _ _ _ _ h₁
  rw [bexec_append _ _ _ _ _ _ hcb] at hA
  obtain ⟨s₂, f₂, h₂, hB⟩ := andThen_eq_cont hA
  obtain ⟨rfl, rfl⟩ := Hb _ _ _ _ _ h₂
  cases f₂ with
  | zero => simp [bexec] at hB
  | succ f₂ =>
      rw [bexec_op_one, hop] at hB
      simp at hB
      obtain ⟨rfl, rfl⟩ := hB
      exact ⟨rfl, by omega⟩

theorem bin_run {vals : List Value} {ca cb : List BInstr} {o : Instr}
    {va vb v : Value} {ka kb da db : Nat}
    (hca : Contained ca = true) (hcb : Contained cb = true)
    (Ra : RunSpec vals ca va ka da) (Rb : RunSpec vals cb vb kb db)
    (hop : ∀ maxStack s, step maxStack vals o (vb :: va :: s) = .ok (v :: s)) :
    RunSpec vals (ca ++ (cb ++ [.op o])) v (ka + kb + 1)
      (max da (db + 1)) := by
  intro maxStack fuel s hs
  rw [bexec_append _ _ _ _ _ _ hca,
    show ka + kb + 1 + fuel = ka + (kb + 1 + fuel) by omega,
    Ra maxStack _ s (by omega)]
  simp only [BOutcome.andThen]
  rw [bexec_append _ _ _ _ _ _ hcb,
    show kb + 1 + fuel = kb + (1 + fuel) by omega,
    Rb maxStack _ (va :: s) (by simp; omega)]
  simp only [BOutcome.andThen]
  rw [show 1 + fuel = fuel + 1 by omega, bexec_op_one, hop]

/-! ### Conditionals -/

theorem drop_branch (ct ce : List BInstr) (x : BInstr) :
    (ct ++ (x :: ce)).drop (ct.length + 1) = ce := by
  induction ct with
  | nil => rfl
  | cons _ ct ih => simp

theorem ite_contained {cc ct ce : List BInstr}
    (hc : Contained cc = true) (ht : Contained ct = true)
    (he : Contained ce = true) :
    Contained (cc ++ (.jmpIfFalse (ct.length + 1) ::
      (ct ++ (.jmp ce.length :: ce)))) = true := by
  apply contained_append _ _ hc
  simp only [Contained, Bool.and_eq_true, decide_eq_true_eq,
    List.length_append, List.length_cons]
  refine ⟨by omega, contained_append _ _ ht ?_⟩
  simp [Contained, he]

/-- The tail after the condition, when the condition was `true`:
run the then-code, then the `jmp` skips the else-code. -/
theorem ite_then_tail (maxStack : Nat) (vals : List Value)
    {ct ce : List BInstr} (ht : Contained ct = true) (fuel : Nat)
    (s : List Value) :
    bexec maxStack vals (fuel + 1)
      (.jmpIfFalse (ct.length + 1) :: (ct ++ (.jmp ce.length :: ce)))
      (.bool true :: s) =
    (bexec maxStack vals fuel ct s).andThen (fun s' f' =>
      match f' with
      | 0 => .outOfFuel
      | f'' + 1 => .cont s' f'') := by
  have hk : ct.length + 1 ≤ ct.length + (ce.length + 1) := by omega
  simp only [bexec, List.length_append, List.length_cons, hk, ↓reduceIte]
  rw [bexec_append _ _ _ _ _ _ ht]
  cases bexec maxStack vals fuel ct s with
  | cont s' f' =>
      simp only [BOutcome.andThen]
      cases f' with
      | zero => simp [bexec]
      | succ f'' => simp [bexec]
  | trap t => rfl
  | outOfFuel => rfl

/-- The tail after the condition, when the condition was `false`:
skip straight to the else-code. -/
theorem ite_else_tail (maxStack : Nat) (vals : List Value)
    (ct ce : List BInstr) (fuel : Nat) (s : List Value) :
    bexec maxStack vals (fuel + 1)
      (.jmpIfFalse (ct.length + 1) :: (ct ++ (.jmp ce.length :: ce)))
      (.bool false :: s) =
    bexec maxStack vals fuel ce s := by
  have hk : ct.length + 1 ≤ ct.length + (ce.length + 1) := by omega
  simp only [bexec, List.length_append, List.length_cons, hk, ↓reduceIte]
  rw [drop_branch]

/-! ## Main specification -/

theorem firstOrder_of_valueOf {τ : Ty} {v : τ.denote} {val : Value}
    (h : valueOf τ v = some val) : firstOrder τ = true := by
  cases τ with
  | arrow _ _ => simp [valueOf] at h
  | _ => rfl

/-- Compiled code is contained, every continuing run is exact, and a
run with enough stack room and fuel succeeds with exactly the leftover
fuel. -/
theorem bcompile_spec {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) (env : Env Γ)
    {vals : List Value} (henv : envValues env = some vals) :
    ∀ {code : List BInstr} {val : Value},
      bcompile e = some code → valueOf τ (e.eval env) = some val →
      Contained code = true ∧ ContSpec vals code val (bcost e env) ∧
        RunSpec vals code val (bcost e env) (bdepth e) := by
  induction e with
  | litNat n =>
      intro code val hcomp hval
      simp only [bcompile, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨rfl, push_cont ?_, push_run ?_⟩
      · intro m s; simp only [step]; split <;> simp
      · intro m s hs; simp [step, hs]
  | litInt n =>
      intro code val hcomp hval
      simp only [bcompile, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨rfl, push_cont ?_, push_run ?_⟩
      · intro m s; simp only [step]; split <;> simp
      · intro m s hs; simp [step, hs]
  | litBool b =>
      intro code val hcomp hval
      simp only [bcompile, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      refine ⟨rfl, push_cont ?_, push_run ?_⟩
      · intro m s; simp only [step]; split <;> simp
      · intro m s hs; simp [step, hs]
  | var x =>
      intro code val hcomp hval
      simp only [bcompile] at hcomp
      split at hcomp
      · simp only [Option.some.injEq] at hcomp; subst hcomp
        have hlook := envValues_lookup x env henv hval
        refine ⟨rfl, push_cont ?_, push_run ?_⟩
        · intro m s; simp only [step, hlook]; split <;> simp
        · intro m s hs; simp [step, hlook, hs]
      · simp at hcomp
  | lam body ih => intro code val hcomp; simp [bcompile] at hcomp
  | app f a ihf iha => intro code val hcomp; simp [bcompile] at hcomp
  | ite c t e ihc iht ihe =>
      intro code val hcomp hval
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
      simp only [hcc, hct, hce, Option.some.injEq] at hcomp
      subst hcomp
      obtain ⟨Cc, Kc, Rc⟩ := ihc env henv hcc (val := .bool (c.eval env)) rfl
      cases hb : c.eval env with
      | true =>
          have hv : valueOf _ (t.eval env) = some val := by
            simpa [Expr.eval, hb] using hval
          obtain ⟨Ct, Kt, Rt⟩ := iht env henv hct hv
          -- the else branch only needs to compile and be contained
          have Ce : Contained ce = true := by
            obtain ⟨ve, hve⟩ := valueOf_some_of_firstOrder
              (firstOrder_of_valueOf hval) (e.eval env)
            exact (ihe env henv hce hve).1
          refine ⟨ite_contained Cc Ct Ce, ?_, ?_⟩
          · intro maxStack fuel s s' fuel' h
            simp only [bcost, hb]
            rw [bexec_append _ _ _ _ _ _ Cc] at h
            obtain ⟨s₁, f₁, h₁, hA⟩ := andThen_eq_cont h
            obtain ⟨rfl, rfl⟩ := Kc _ _ _ _ _ h₁
            rw [hb] at hA
            cases f₁ with
            | zero => simp [bexec] at hA
            | succ f₁ =>
                rw [ite_then_tail _ _ Ct] at hA
                obtain ⟨s₂, f₂, h₂, hB⟩ := andThen_eq_cont hA
                obtain ⟨rfl, rfl⟩ := Kt _ _ _ _ _ h₂
                cases f₂ with
                | zero => simp at hB
                | succ f₂ =>
                    simp at hB
                    obtain ⟨rfl, rfl⟩ := hB
                    exact ⟨rfl, by omega⟩
          · intro maxStack fuel s hs
            simp only [bcost, hb, bdepth] at hs ⊢
            rw [bexec_append _ _ _ _ _ _ Cc,
              show bcost c env + 1 + (bcost t env + 1) + fuel =
                bcost c env + ((bcost t env + 1 + fuel) + 1) by omega,
              Rc maxStack _ s (by omega)]
            simp only [BOutcome.andThen]
            rw [hb, ite_then_tail _ _ Ct,
              show bcost t env + 1 + fuel = bcost t env + (fuel + 1) by omega,
              Rt maxStack _ s (by omega)]
            rfl
      | false =>
          have hv : valueOf _ (e.eval env) = some val := by
            simpa [Expr.eval, hb] using hval
          obtain ⟨Ce, Ke, Re⟩ := ihe env henv hce hv
          have Ct : Contained ct = true := by
            obtain ⟨vt, hvt⟩ := valueOf_some_of_firstOrder
              (firstOrder_of_valueOf hval) (t.eval env)
            exact (iht env henv hct hvt).1
          refine ⟨ite_contained Cc Ct Ce, ?_, ?_⟩
          · intro maxStack fuel s s' fuel' h
            simp only [bcost, hb]
            rw [bexec_append _ _ _ _ _ _ Cc] at h
            obtain ⟨s₁, f₁, h₁, hA⟩ := andThen_eq_cont h
            obtain ⟨rfl, rfl⟩ := Kc _ _ _ _ _ h₁
            rw [hb] at hA
            cases f₁ with
            | zero => simp [bexec] at hA
            | succ f₁ =>
                rw [ite_else_tail] at hA
                obtain ⟨rfl, rfl⟩ := Ke _ _ _ _ _ hA
                exact ⟨rfl, by omega⟩
          · intro maxStack fuel s hs
            simp only [bcost, hb, bdepth] at hs ⊢
            rw [bexec_append _ _ _ _ _ _ Cc,
              show bcost c env + 1 + bcost e env + fuel =
                bcost c env + ((bcost e env + fuel) + 1) by omega,
              Rc maxStack _ s (by omega)]
            simp only [BOutcome.andThen]
            rw [hb, ite_else_tail, Re maxStack _ s (by omega)]
  | add a b iha ihb =>
      intro code val hcomp hval
      simp only [bcompile] at hcomp
      cases hca : bcompile a with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : bcompile b with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      obtain ⟨Ca, Ka, Ra⟩ := iha env henv hca rfl
      obtain ⟨Cb, Kb, Rb⟩ := ihb env henv hcb rfl
      have hop : ∀ m s, step m vals .add
          (.int (b.eval env) :: .int (a.eval env) :: s) =
            .ok (.int (a.eval env + b.eval env) :: s) := by
        intro m s; rfl
      exact ⟨bin_contained Ca Cb, bin_cont Ca Cb Ka Kb hop,
        bin_run Ca Cb Ra Rb hop⟩
  | sub a b iha ihb =>
      intro code val hcomp hval
      simp only [bcompile] at hcomp
      cases hca : bcompile a with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : bcompile b with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      obtain ⟨Ca, Ka, Ra⟩ := iha env henv hca rfl
      obtain ⟨Cb, Kb, Rb⟩ := ihb env henv hcb rfl
      have hop : ∀ m s, step m vals .sub
          (.int (b.eval env) :: .int (a.eval env) :: s) =
            .ok (.int (a.eval env - b.eval env) :: s) := by
        intro m s; rfl
      exact ⟨bin_contained Ca Cb, bin_cont Ca Cb Ka Kb hop,
        bin_run Ca Cb Ra Rb hop⟩
  | mul a b iha ihb =>
      intro code val hcomp hval
      simp only [bcompile] at hcomp
      cases hca : bcompile a with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : bcompile b with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      obtain ⟨Ca, Ka, Ra⟩ := iha env henv hca rfl
      obtain ⟨Cb, Kb, Rb⟩ := ihb env henv hcb rfl
      have hop : ∀ m s, step m vals .mul
          (.int (b.eval env) :: .int (a.eval env) :: s) =
            .ok (.int (a.eval env * b.eval env) :: s) := by
        intro m s; rfl
      exact ⟨bin_contained Ca Cb, bin_cont Ca Cb Ka Kb hop,
        bin_run Ca Cb Ra Rb hop⟩
  | lt a b iha ihb =>
      intro code val hcomp hval
      simp only [bcompile] at hcomp
      cases hca : bcompile a with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : bcompile b with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      obtain ⟨Ca, Ka, Ra⟩ := iha env henv hca rfl
      obtain ⟨Cb, Kb, Rb⟩ := ihb env henv hcb rfl
      have hop : ∀ m s, step m vals .lt
          (.int (b.eval env) :: .int (a.eval env) :: s) =
            .ok (.bool (decide (a.eval env < b.eval env)) :: s) := by
        intro m s; rfl
      exact ⟨bin_contained Ca Cb, bin_cont Ca Cb Ka Kb hop,
        bin_run Ca Cb Ra Rb hop⟩
  | eqNat a b iha ihb =>
      intro code val hcomp hval
      simp only [bcompile] at hcomp
      cases hca : bcompile a with
      | none => simp [hca] at hcomp
      | some ca =>
      cases hcb : bcompile b with
      | none => simp [hca, hcb] at hcomp
      | some cb =>
      simp only [hca, hcb, Option.some.injEq] at hcomp; subst hcomp
      simp only [Expr.eval, valueOf, Option.some.injEq] at hval; subst hval
      obtain ⟨Ca, Ka, Ra⟩ := iha env henv hca rfl
      obtain ⟨Cb, Kb, Rb⟩ := ihb env henv hcb rfl
      have hop : ∀ m s, step m vals .eqNat
          (.nat (b.eval env) :: .nat (a.eval env) :: s) =
            .ok (.bool (decide (a.eval env = b.eval env)) :: s) := by
        intro m s; rfl
      exact ⟨bin_contained Ca Cb, bin_cont Ca Cb Ka Kb hop,
        bin_run Ca Cb Ra Rb hop⟩
  | «repeat» count stepE init ihc ihs ihi =>
      intro code val hcomp; simp [bcompile] at hcomp

/-! ## Corollaries -/

/-- Compiled code never jumps outside itself (no environment needed). -/
theorem bcompile_contained {Γ : List Ty} {τ : Ty} {e : Expr Γ τ} :
    ∀ {code : List BInstr}, bcompile e = some code → Contained code = true := by
  induction e with
  | litNat n => intro code h; simp only [bcompile, Option.some.injEq] at h; subst h; rfl
  | litInt n => intro code h; simp only [bcompile, Option.some.injEq] at h; subst h; rfl
  | litBool b => intro code h; simp only [bcompile, Option.some.injEq] at h; subst h; rfl
  | var x =>
      intro code h
      simp only [bcompile] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp at h
  | lam body ih => intro code h; simp [bcompile] at h
  | app f a ihf iha => intro code h; simp [bcompile] at h
  | ite c t e ihc iht ihe =>
      intro code h
      simp only [bcompile] at h
      cases hc : bcompile c with
      | none => simp [hc] at h
      | some cc =>
      cases ht : bcompile t with
      | none => simp [hc, ht] at h
      | some ct =>
      cases he : bcompile e with
      | none => simp [hc, ht, he] at h
      | some ce =>
      simp only [hc, ht, he, Option.some.injEq] at h; subst h
      exact ite_contained (ihc hc) (iht ht) (ihe he)
  | add a b iha ihb =>
      intro code h
      simp only [bcompile] at h
      cases ha : bcompile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : bcompile b with
      | none => simp [ha, hb] at h
      | some cb =>
      simp only [ha, hb, Option.some.injEq] at h; subst h
      exact bin_contained (iha ha) (ihb hb)
  | sub a b iha ihb =>
      intro code h
      simp only [bcompile] at h
      cases ha : bcompile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : bcompile b with
      | none => simp [ha, hb] at h
      | some cb =>
      simp only [ha, hb, Option.some.injEq] at h; subst h
      exact bin_contained (iha ha) (ihb hb)
  | mul a b iha ihb =>
      intro code h
      simp only [bcompile] at h
      cases ha : bcompile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : bcompile b with
      | none => simp [ha, hb] at h
      | some cb =>
      simp only [ha, hb, Option.some.injEq] at h; subst h
      exact bin_contained (iha ha) (ihb hb)
  | lt a b iha ihb =>
      intro code h
      simp only [bcompile] at h
      cases ha : bcompile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : bcompile b with
      | none => simp [ha, hb] at h
      | some cb =>
      simp only [ha, hb, Option.some.injEq] at h; subst h
      exact bin_contained (iha ha) (ihb hb)
  | eqNat a b iha ihb =>
      intro code h
      simp only [bcompile] at h
      cases ha : bcompile a with
      | none => simp [ha] at h
      | some ca =>
      cases hb : bcompile b with
      | none => simp [ha, hb] at h
      | some cb =>
      simp only [ha, hb, Option.some.injEq] at h; subst h
      exact bin_contained (iha ha) (ihb hb)
  | «repeat» count stepE init ihc ihs ihi => intro code h; simp [bcompile] at h

/-- Semantic preservation in front of arbitrary following code: with
stack room `bdepth e` and fuel `bcost e env + fuel`, the compiled code
pushes the encoding of `Expr.eval` and hands exactly `fuel` to `rest`. -/
theorem bcompile_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List BInstr} {val : Value}
    (henv : envValues env = some vals) (hcomp : bcompile e = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack fuel : Nat) (rest : List BInstr) (s : List Value)
    (hs : s.length + bdepth e ≤ maxStack) :
    bexec maxStack vals (bcost e env + fuel) (code ++ rest) s =
      bexec maxStack vals fuel rest (val :: s) := by
  obtain ⟨C, -, R⟩ := bcompile_spec e env henv hcomp hval
  rw [bexec_append _ _ _ _ _ _ C, R maxStack fuel s hs]
  rfl

/-- Top-level run: exactly `bcost e env` fuel is consumed. -/
theorem brun_correct {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List BInstr} {val : Value}
    (henv : envValues env = some vals) (hcomp : bcompile e = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack fuel : Nat) (hs : bdepth e ≤ maxStack) :
    brun maxStack (bcost e env + fuel) vals code = .cont [val] fuel := by
  obtain ⟨-, -, R⟩ := bcompile_spec e env henv hcomp hval
  simp only [brun, R maxStack fuel [] (by simpa using hs)]

/-- Minimality: with less fuel than the taken path needs, execution
never continues, under any stack bound and initial stack. -/
theorem bcompile_fuel_minimal {Γ : List Ty} {τ : Ty} (e : Expr Γ τ)
    (env : Env Γ) {vals : List Value} {code : List BInstr} {val : Value}
    (henv : envValues env = some vals) (hcomp : bcompile e = some code)
    (hval : valueOf τ (e.eval env) = some val)
    (maxStack fuel : Nat) (hf : fuel < bcost e env)
    (s s' : List Value) (fuel' : Nat) :
    bexec maxStack vals fuel code s ≠ .cont s' fuel' := by
  intro h
  obtain ⟨-, K, -⟩ := bcompile_spec e env henv hcomp hval
  have := (K _ _ _ _ _ h).2
  omega

/-- Untaken-branch independence at the VM level: when the condition
evaluates to `true`, the else branch can be replaced by any other
compilable expression without changing the outcome, for *every* fuel,
stack bound and initial stack (traps, out-of-fuel and leftover fuel
included).  This is the regression condition asked for in quest
thread 11, seq 10, which the `select` scheme does not satisfy. -/
theorem ite_untaken_else {Γ : List Ty} {τ : Ty} (c : Expr Γ .bool)
    (t e₁ e₂ : Expr Γ τ) (env : Env Γ) {vals : List Value}
    (henv : envValues env = some vals) (hc : c.eval env = true)
    {code₁ code₂ : List BInstr}
    (h₁ : bcompile (.ite c t e₁) = some code₁)
    (h₂ : bcompile (.ite c t e₂) = some code₂) :
    ∀ (maxStack fuel : Nat) (s : List Value),
      bexec maxStack vals fuel code₁ s = bexec maxStack vals fuel code₂ s := by
  intro maxStack fuel s
  simp only [bcompile] at h₁ h₂
  cases hcc : bcompile c with
  | none => simp [hcc] at h₁
  | some cc =>
  cases hct : bcompile t with
  | none => simp [hcc, hct] at h₁
  | some ct =>
  cases hce₁ : bcompile e₁ with
  | none => simp [hcc, hct, hce₁] at h₁
  | some ce₁ =>
  cases hce₂ : bcompile e₂ with
  | none => simp [hcc, hct, hce₂] at h₂
  | some ce₂ =>
  simp only [hcc, hct, hce₁, hce₂, Option.some.injEq] at h₁ h₂
  subst h₁; subst h₂
  obtain ⟨Cc, Kc, -⟩ := bcompile_spec c env henv hcc (val := .bool (c.eval env)) rfl
  have Ct := bcompile_contained hct
  rw [bexec_append _ _ _ _ _ _ Cc, bexec_append _ _ _ _ _ _ Cc]
  cases hx : bexec maxStack vals fuel cc s with
  | trap t => rfl
  | outOfFuel => rfl
  | cont s₁ f₁ =>
      obtain ⟨rfl, -⟩ := Kc _ _ _ _ _ hx
      simp only [BOutcome.andThen]
      rw [hc]
      cases f₁ with
      | zero => simp [bexec]
      | succ f₁ => rw [ite_then_tail _ _ Ct, ite_then_tail _ _ Ct]

/-- Dually, when the condition evaluates to `false`, the then branch
can be replaced by any other compilable expression without changing
the outcome, for every fuel, stack bound and initial stack. -/
theorem ite_untaken_then {Γ : List Ty} {τ : Ty} (c : Expr Γ .bool)
    (t₁ t₂ e : Expr Γ τ) (env : Env Γ) {vals : List Value}
    (henv : envValues env = some vals) (hc : c.eval env = false)
    {code₁ code₂ : List BInstr}
    (h₁ : bcompile (.ite c t₁ e) = some code₁)
    (h₂ : bcompile (.ite c t₂ e) = some code₂) :
    ∀ (maxStack fuel : Nat) (s : List Value),
      bexec maxStack vals fuel code₁ s = bexec maxStack vals fuel code₂ s := by
  intro maxStack fuel s
  simp only [bcompile] at h₁ h₂
  cases hcc : bcompile c with
  | none => simp [hcc] at h₁
  | some cc =>
  cases hct₁ : bcompile t₁ with
  | none => simp [hcc, hct₁] at h₁
  | some ct₁ =>
  cases hct₂ : bcompile t₂ with
  | none => simp [hcc, hct₂] at h₂
  | some ct₂ =>
  cases hce : bcompile e with
  | none => simp [hcc, hct₁, hce] at h₁
  | some ce =>
  simp only [hcc, hct₁, hct₂, hce, Option.some.injEq] at h₁ h₂
  subst h₁; subst h₂
  obtain ⟨Cc, Kc, -⟩ := bcompile_spec c env henv hcc (val := .bool (c.eval env)) rfl
  rw [bexec_append _ _ _ _ _ _ Cc, bexec_append _ _ _ _ _ _ Cc]
  cases hx : bexec maxStack vals fuel cc s with
  | trap t => rfl
  | outOfFuel => rfl
  | cont s₁ f₁ =>
      obtain ⟨rfl, -⟩ := Kc _ _ _ _ _ hx
      simp only [BOutcome.andThen]
      rw [hc]
      cases f₁ with
      | zero => simp [bexec]
      | succ f₁ => rw [ite_else_tail, ite_else_tail]

end AxiomVM
