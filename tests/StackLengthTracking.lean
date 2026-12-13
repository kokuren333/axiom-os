import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.CompileDepthTail
import AxiomProofs.ReceiverSourceCompare

open AxiomVM AxiomVM.Kernel
open AxiomProofs.CompileDepth
open AxiomProofs.CompileDepthTail
open AxiomProofs.ReceiverSourceCompare

/-! Lane 2 round 97: stack-length tracking (unverified item 100,
    execution-side exactness).

    Round 95 proved the upper-bound direction of the general peak
    theorem (`execPartial_done_mono`: a larger cap never turns a
    `.done` into a trap) and round 96 proved peak attainment on
    the formula side (`peakDepth_attained`: the peak of a
    non-empty list is the running depth of one of its non-empty
    prefixes). The missing piece named by round 96 was the
    stack-length tracking lemma — the stack length after executing
    a prefix equals its `depthAfter`. This file proves it, in
    full generality over all instruction lists, and uses it to
    prove the exactness direction: at any cap strictly below the
    peak, a run can never complete (`.done` is impossible), no
    matter the fuel, the environment, or what the code would do
    about types — the statement is deliberately "not `.done`"
    rather than "traps with `.stackOverflow`", because a
    type-mismatched program can trap with a different trap
    before reaching the peak push (e.g. `[pushBool true, pushInt 1,
    .add, ...]` traps `.typeMismatch` at cap 2 while its peak is
    3). The `.stackOverflow` form is pinned on concrete code
    (D, C, A) below, where the values are known good.

    (1) `step_length`: a successful step changes the stack length
    by exactly `instrDelta i` — the only cap-sensitive part of
    `step` is the push/load guard, and the arithmetic/select
    branches never consult the cap.
    (2) `step_length_le`: a successful step from a stack within
    the cap stays within the cap.
    (3) `execPartial_length_done`: a completed partial run ends
    with stack length `s.length + depthAfter code`.
    (4) `execPartial_done_peak_bound`: a completed run implies
    `s.length + peakDepth code ≤ cap` — the run's own peak fits
    under the cap it ran at.
    (5) `execPartial_not_done_below_peak`: at any cap strictly
    below the peak, `.done` is impossible. This is the exactness
    direction of the general peak theorem for all code.
    (6) Pins: D peaks at 3, completes at cap 3, traps
    `.stackOverflow` at cap 2 (5th instruction); C and A peak
    at 2, complete at cap 2, trap `.stackOverflow` at cap 1
    (2nd instruction).

    What is still NOT proved (item 100 stays open): the
    "completes at the peak" direction for compiled addition
    trees as one assembled theorem — the pieces exist
    (`compile_budget_correct` in `src/AxiomVM/VM.lean` gives
    completion at stack depth `stackDepth e`, lane 1 round 104
    gives `peakDepth (compile e) = treePeak r`), but assembling
    them into `execPartial (peak t) completes` for every addition
    tree is not done here. No `src/` change, no verifier or
    trust-boundary change. No `sorry` / `admit`.
-/

/-- A successful step changes the stack length by exactly the
    instruction's delta. -/
theorem step_length {m : Nat} {env : List Value}
    {i : Instr} {s s' : List Value} (hok : step m env i s = .ok s') :
    (s'.length : Int) = (s.length : Int) + instrDelta i := by
  cases i with
  | pushNat n =>
    by_cases hc : s.length < m
    · have h : s' = .nat n :: s := by
        have := hok; simp [step, hc] at this; exact this.symm
      rw [h]; simp [instrDelta]
    · simp [step, hc] at hok
  | pushInt n =>
    by_cases hc : s.length < m
    · have h : s' = .int n :: s := by
        have := hok; simp [step, hc] at this; exact this.symm
      rw [h]; simp [instrDelta]
    · simp [step, hc] at hok
  | pushBool b =>
    by_cases hc : s.length < m
    · have h : s' = .bool b :: s := by
        have := hok; simp [step, hc] at this; exact this.symm
      rw [h]; simp [instrDelta]
    · simp [step, hc] at hok
  | load j =>
    cases he : env[j]? with
    | none => simp [step, he] at hok
    | some v =>
      by_cases hc : s.length < m
      · have h : s' = v :: s := by
          have := hok; simp [step, he, hc] at this; exact this.symm
        rw [h]; simp [instrDelta]
      · simp [step, he, hc] at hok
  | add =>
    cases s with
    | nil => simp [step] at hok
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok
      | cons b s2 =>
        cases a <;> cases b <;> simp [step] at hok <;> rw [← hok] <;>
        simp only [List.length_cons, instrDelta] <;> omega
  | sub =>
    cases s with
    | nil => simp [step] at hok
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok
      | cons b s2 =>
        cases a <;> cases b <;> simp [step] at hok <;> rw [← hok] <;>
        simp only [List.length_cons, instrDelta] <;> omega
  | mul =>
    cases s with
    | nil => simp [step] at hok
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok
      | cons b s2 =>
        cases a <;> cases b <;> simp [step] at hok <;> rw [← hok] <;>
        simp only [List.length_cons, instrDelta] <;> omega
  | lt =>
    cases s with
    | nil => simp [step] at hok
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok
      | cons b s2 =>
        cases a <;> cases b <;> simp [step] at hok <;> rw [← hok] <;>
        simp only [List.length_cons, instrDelta] <;> omega
  | eqNat =>
    cases s with
    | nil => simp [step] at hok
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok
      | cons b s2 =>
        cases a <;> cases b <;> simp [step] at hok <;> rw [← hok] <;>
        simp only [List.length_cons, instrDelta] <;> omega
  | select =>
    cases s with
    | nil => simp [step] at hok
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok
      | cons b s2 =>
        cases s2 with
        | nil => simp [step] at hok
        | cons c s3 =>
          cases a <;> cases b <;> cases c <;> simp [step] at hok <;> rw [← hok] <;>
          simp only [List.length_cons, instrDelta] <;> omega

/-- A successful step from a stack within the cap stays within
    the cap. -/
theorem step_length_le {m : Nat} {env : List Value}
    {i : Instr} {s s' : List Value} (hs : s.length ≤ m)
    (hok : step m env i s = .ok s') : s'.length ≤ m := by
  have hl := step_length hok
  cases i with
  | pushNat n =>
    by_cases hc : s.length < m
    · have h : s' = .nat n :: s := by
        have := hok; simp [step, hc] at this; exact this.symm
      rw [h]; simp; omega
    · simp [step, hc] at hok
  | pushInt n =>
    by_cases hc : s.length < m
    · have h : s' = .int n :: s := by
        have := hok; simp [step, hc] at this; exact this.symm
      rw [h]; simp; omega
    · simp [step, hc] at hok
  | pushBool b =>
    by_cases hc : s.length < m
    · have h : s' = .bool b :: s := by
        have := hok; simp [step, hc] at this; exact this.symm
      rw [h]; simp; omega
    · simp [step, hc] at hok
  | load j =>
    cases he : env[j]? with
    | none => simp [step, he] at hok
    | some v =>
      by_cases hc : s.length < m
      · have h : s' = v :: s := by
          have := hok; simp [step, he, hc] at this; exact this.symm
        rw [h]; simp; omega
      · simp [step, he, hc] at hok
  | add => simp only [instrDelta] at hl; omega
  | sub => simp only [instrDelta] at hl; omega
  | mul => simp only [instrDelta] at hl; omega
  | lt => simp only [instrDelta] at hl; omega
  | eqNat => simp only [instrDelta] at hl; omega
  | select => simp only [instrDelta] at hl; omega

/-- A completed partial run ends with stack length `s.length +
    depthAfter code`: the stack length tracks the instruction
    list's running depth exactly. -/
theorem execPartial_length_done {m : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (s s' : List Value) (u : Nat),
    execPartial m env fuel code s = .done s' u →
    (s'.length : Int) = (s.length : Int) + depthAfter code := by
  intro fuel
  induction fuel with
  | zero =>
    intro code s s' u hd
    cases code with
    | nil =>
      have h : s' = s := by
        have := hd; simp [execPartial] at this; exact this.1.symm
      rw [h]; simp [depthAfter]
    | cons i code => simp [execPartial] at hd
  | succ fuel ih =>
    intro code s s' u hd
    cases code with
    | nil =>
      have h : s' = s := by
        have := hd; simp [execPartial] at this; exact this.1.symm
      rw [h]; simp [depthAfter]
    | cons i code =>
      simp only [execPartial] at hd
      cases hstep : step m env i s with
      | error t => simp [hstep] at hd
      | ok s'' =>
        simp only [hstep] at hd
        cases hrec : execPartial m env fuel code s'' with
        | done s''' u' =>
          have hlen := ih code s'' s''' u' hrec
          have hs := step_length hstep
          have h1 : s' = s''' := by
            have := hd; simp [hrec] at this; exact this.1.symm
          rw [h1]
          rw [show depthAfter (i :: code)
              = instrDelta i + depthAfter code from rfl]
          omega
        | suspended c s''' u' => simp [hrec] at hd
        | trapped t u' => simp [hrec] at hd

/-- A completed run implies the run's own peak fits under the
    cap it ran at: `s.length + peakDepth code ≤ cap`. -/
theorem execPartial_done_peak_bound {m : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (s : List Value),
    (s.length : Int) ≤ m →
    ∀ (s' : List Value) (u : Nat),
    execPartial m env fuel code s = .done s' u →
    (s.length : Int) + peakDepth code ≤ m := by
  intro fuel
  induction fuel with
  | zero =>
    intro code s hs s' u hd
    cases code with
    | nil => simpa [peakDepth] using hs
    | cons i code => simp [execPartial] at hd
  | succ fuel ih =>
    intro code s hs s' u hd
    cases code with
    | nil => simpa [peakDepth] using hs
    | cons i code =>
      simp only [execPartial] at hd
      cases hstep : step m env i s with
      | error t => simp [hstep] at hd
      | ok s'' =>
        simp only [hstep] at hd
        cases hrec : execPartial m env fuel code s'' with
        | done s''' u' =>
          have hsN : s.length ≤ m := by exact_mod_cast hs
          have hle : s''.length ≤ m := step_length_le hsN hstep
          have hlen : (s''.length : Int)
              = (s.length : Int) + instrDelta i := step_length hstep
          have hih := ih code s'' (by exact_mod_cast hle) s''' u' hrec
          rw [show peakDepth (i :: code)
              = max (instrDelta i) (instrDelta i + peakDepth code) from rfl]
          omega
        | suspended c s''' u' => simp [hrec] at hd
        | trapped t u' => simp [hrec] at hd

/-- Exactness direction of the general peak theorem: at any cap
    strictly below the peak, a run starting from the empty stack
    can never complete — whatever the fuel, the environment, or
    the code's type behaviour. -/
theorem execPartial_not_done_below_peak {m : Nat} {env : List Value}
    {code : List Instr} (h : (m : Int) < peakDepth code) :
    ∀ (fuel : Nat) (s' : List Value) (u : Nat),
    execPartial m env fuel code [] ≠ .done s' u := by
  intro fuel s' u hd
  have hb := execPartial_done_peak_bound fuel code []
    (by simp) s' u hd
  have hb' : peakDepth code ≤ (m : Int) := by simpa using hb
  omega

/-- D pins: peak 3, completes at cap 3, traps `.stackOverflow`
    at cap 2 on the 5th instruction. -/
theorem peak_exactness_D :
    peakDepth codeD = 3 ∧
    execPartial 3 [] 7 codeD [] = .done [.int 10] 7 ∧
    execPartial 2 [] 7 codeD [] = .trapped .stackOverflow 5 ∧
    ∀ (fuel : Nat) (s' : List Value) (u : Nat),
      execPartial 2 [] fuel codeD [] ≠ .done s' u :=
  ⟨by decide, rfl, rfl,
   execPartial_not_done_below_peak (by decide : (2 : Int) < peakDepth codeD)⟩

/-- C pins: peak 2, completes at cap 2, traps `.stackOverflow`
    at cap 1 on the 2nd instruction. -/
theorem peak_exactness_C :
    peakDepth codeOnes8 = 2 ∧
    execPartial 2 [] 15 codeOnes8 [] = .done [.int 8] 15 ∧
    execPartial 1 [] 15 codeOnes8 [] = .trapped .stackOverflow 2 ∧
    ∀ (fuel : Nat) (s' : List Value) (u : Nat),
      execPartial 1 [] fuel codeOnes8 [] ≠ .done s' u :=
  ⟨by decide, rfl, rfl,
   execPartial_not_done_below_peak (by decide : (1 : Int) < peakDepth codeOnes8)⟩

/-- A pins: peak 2, completes at cap 2, traps `.stackOverflow`
    at cap 1 on the 2nd instruction. -/
theorem peak_exactness_A :
    peakDepth codeOnes7 = 2 ∧
    execPartial 2 [] 13 codeOnes7 [] = .done [.int 7] 13 ∧
    execPartial 1 [] 13 codeOnes7 [] = .trapped .stackOverflow 2 ∧
    ∀ (fuel : Nat) (s' : List Value) (u : Nat),
      execPartial 1 [] fuel codeOnes7 [] ≠ .done s' u :=
  ⟨by decide, rfl, rfl,
   execPartial_not_done_below_peak (by decide : (1 : Int) < peakDepth codeOnes7)⟩

/-- Summary: the stack-length tracking lemma, the peak bound for
    completed runs, the general exactness direction, and the
    D/C/A pins. -/
theorem stack_length_tracking97 :
    (∀ {m : Nat} {env : List Value} {i : Instr} {s s' : List Value},
      step m env i s = .ok s' →
      (s'.length : Int) = (s.length : Int) + instrDelta i) ∧
    (∀ {m : Nat} {env : List Value} (fuel : Nat) (code : List Instr)
      (s s' : List Value) (u : Nat),
      execPartial m env fuel code s = .done s' u →
      (s'.length : Int) = (s.length : Int) + depthAfter code) ∧
    (∀ {m : Nat} {env : List Value} {code : List Instr},
      (m : Int) < peakDepth code → ∀ (fuel : Nat) (s' : List Value) (u : Nat),
      execPartial m env fuel code [] ≠ .done s' u) ∧
    peakDepth codeD = 3 ∧ peakDepth codeOnes8 = 2 ∧ peakDepth codeOnes7 = 2 :=
  ⟨@step_length, @execPartial_length_done,
   @execPartial_not_done_below_peak,
   peak_exactness_D.1, peak_exactness_C.1, peak_exactness_A.1⟩

#print axioms step_length
#print axioms step_length_le
#print axioms execPartial_length_done
#print axioms execPartial_done_peak_bound
#print axioms execPartial_not_done_below_peak
#print axioms peak_exactness_D
#print axioms peak_exactness_C
#print axioms peak_exactness_A
#print axioms stack_length_tracking97
