import AxiomVM.Kernel
import AxiomVM.VM

open AxiomVM AxiomVM.Kernel

/-! Lane 2 round 95: execution-side lemmas for the general peak
    theorem (unverified item 100).

    Lane 1 round 104 (`proofs/AxiomProofs/PeakFormula.lean`) proved
    the peak formula on the formula side (`peakDepth (compile e) =
    treePeak r`) and left two execution-side lemmas unproved, in
    lane-2 scope: the upper monotonicity of `execPartial` in its
    stack cap, and the right-subtree stack carryover (the right
    subtree runs with one value already on the stack, so its peak
    shifts by 1). This file proves the first in full generality
    and pins the second on concrete code.

    (1) `step_ok_mono`: a step that succeeds at cap `m` succeeds
    identically at any larger cap `m'` — the only cap-sensitive
    part of `step` is the `s.length < maxStack` guard on
    push/load (`src/AxiomVM/VM.lean`:91-100); the arithmetic /
    select branches never consult the cap.
    (2) `execPartial_done_mono`: a run that completes at cap `m`
    completes identically (same final stack, same instruction
    count) at any larger cap. In particular a larger cap can
    never turn a `.done` into a trap — the upper-bound direction
    of the general peak theorem.
    (3) Carryover pins: D's right subtree `(3+4)`, code
    `[pushInt 3, pushInt 4, .add]`, needs cap 3 from a 1-deep
    stack (the left result is already there) but only cap 2 from
    an empty stack; one less traps with `.stackOverflow` in both
    positions. That is the `1 + P(b)` shift, pinned on the
    product `execPartial`.

    Scope: (1) and (2) are general theorems over all code. The
    full general peak theorem (for every addition tree `t`,
    `execPartial (peak t)` completes and `execPartial (peak t - 1)`
    traps) is still NOT proved — the exactness direction needs a
    peak-attainment lemma (the run really reaches the peak), which
    is open. No `src/` change, no verifier or trust-boundary
    change. No `sorry` / `admit`.
-/

/-- A successful step stays successful at a larger cap. -/
theorem step_ok_mono {m m' : Nat} (h : m ≤ m') {env : List Value}
    {i : Instr} {s s' : List Value} (hok : step m env i s = .ok s') :
    step m' env i s = .ok s' := by
  cases i with
  | pushNat n =>
    by_cases hc : s.length < m
    · have hc' : s.length < m' := by omega
      simp [step, hc, hc'] at hok ⊢ <;> exact hok
    · simp [step, hc] at hok
  | pushInt n =>
    by_cases hc : s.length < m
    · have hc' : s.length < m' := by omega
      simp [step, hc, hc'] at hok ⊢ <;> exact hok
    · simp [step, hc] at hok
  | pushBool b =>
    by_cases hc : s.length < m
    · have hc' : s.length < m' := by omega
      simp [step, hc, hc'] at hok ⊢ <;> exact hok
    · simp [step, hc] at hok
  | load j =>
    cases he : env[j]? with
    | none => simp [step, he] at hok
    | some v =>
      by_cases hc : s.length < m
      · have hc' : s.length < m' := by omega
        simp [step, he, hc, hc'] at hok ⊢ <;> exact hok
      · simp [step, he, hc] at hok
  | add =>
    cases s with
    | nil => simp [step] at hok ⊢
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok ⊢
      | cons b s2 => cases a <;> cases b <;> simp [step] at hok ⊢ <;> exact hok
  | sub =>
    cases s with
    | nil => simp [step] at hok ⊢
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok ⊢
      | cons b s2 => cases a <;> cases b <;> simp [step] at hok ⊢ <;> exact hok
  | mul =>
    cases s with
    | nil => simp [step] at hok ⊢
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok ⊢
      | cons b s2 => cases a <;> cases b <;> simp [step] at hok ⊢ <;> exact hok
  | lt =>
    cases s with
    | nil => simp [step] at hok ⊢
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok ⊢
      | cons b s2 => cases a <;> cases b <;> simp [step] at hok ⊢ <;> exact hok
  | eqNat =>
    cases s with
    | nil => simp [step] at hok ⊢
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok ⊢
      | cons b s2 => cases a <;> cases b <;> simp [step] at hok ⊢ <;> exact hok
  | select =>
    cases s with
    | nil => simp [step] at hok ⊢
    | cons a s1 =>
      cases s1 with
      | nil => simp [step] at hok ⊢
      | cons b s2 =>
        cases s2 with
        | nil => simp [step] at hok ⊢
        | cons c s3 =>
          cases a <;> cases b <;> cases c <;> simp [step] at hok ⊢ <;> exact hok

/-- A run that completes at cap `m` completes identically at any
    larger cap: a larger cap never turns a `.done` into a trap. -/
theorem execPartial_done_mono {m m' : Nat} (h : m ≤ m')
    {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (s : List Value)
      (s' : List Value) (u : Nat),
    execPartial m env fuel code s = .done s' u →
    execPartial m' env fuel code s = .done s' u := by
  intro fuel
  induction fuel with
  | zero =>
    intro code s s' u hd
    cases code with
    | nil => exact hd
    | cons i code => simp [execPartial] at hd
  | succ fuel ih =>
    intro code s s' u hd
    cases code with
    | nil => exact hd
    | cons i code =>
      simp only [execPartial] at hd ⊢
      cases hstep : step m env i s with
      | error t => simp [hstep] at hd
      | ok s'' =>
        have hstep' : step m' env i s = .ok s'' := step_ok_mono h hstep
        simp only [hstep'] 
        cases hrec : execPartial m env fuel code s'' with
        | done s''' u' =>
          have hrec' : execPartial m' env fuel code s'' = .done s''' u' :=
            ih code s'' s''' u' hrec
          simpa [hstep, hrec, hrec'] using hd
        | suspended c s''' u' => simp [hstep, hrec] at hd
        | trapped t u' => simp [hstep, hrec] at hd

/-- Carryover pin (D's right subtree `(3+4)`): from a 1-deep
    stack the right subtree needs cap 3 — one more than the cap 2
    it needs from an empty stack. -/
theorem carryover_right_subtree_D :
    execPartial 3 [] 7 [.pushInt 3, .pushInt 4, .add] [.int 3]
      = .done [.int 7, .int 3] 3 ∧
    execPartial 2 [] 7 [.pushInt 3, .pushInt 4, .add] []
      = .done [.int 7] 3 ∧
    (∃ u, execPartial 2 [] 7 [.pushInt 3, .pushInt 4, .add] [.int 3]
      = .trapped .stackOverflow u) ∧
    (∃ u, execPartial 1 [] 7 [.pushInt 3, .pushInt 4, .add] []
      = .trapped .stackOverflow u) :=
  ⟨rfl, rfl, ⟨2, rfl⟩, ⟨2, rfl⟩⟩

/-- Summary: the two general lemmas plus the carryover shift. -/
theorem exec_cap_mono_carryover_summary :
    (∀ {m m' : Nat}, m ≤ m' → ∀ (fuel : Nat) (code : List Instr)
      (s s' : List Value) (u : Nat),
      execPartial m [] fuel code s = .done s' u →
      execPartial m' [] fuel code s = .done s' u) ∧
    execPartial 3 [] 7 [.pushInt 3, .pushInt 4, .add] [.int 3]
      = .done [.int 7, .int 3] 3 ∧
    execPartial 2 [] 7 [.pushInt 3, .pushInt 4, .add] []
      = .done [.int 7] 3 :=
  ⟨fun h => execPartial_done_mono h, rfl, rfl⟩

#print axioms step_ok_mono
#print axioms execPartial_done_mono
#print axioms carryover_right_subtree_D
#print axioms exec_cap_mono_carryover_summary
