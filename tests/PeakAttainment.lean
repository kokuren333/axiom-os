import AxiomProofs.CompileDepthTail
import AxiomProofs.ReceiverSourceCompare

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.CompileDepthTail
open AxiomProofs.ReceiverSourceCompare

/-! Lane 2 round 96: peak attainment (unverified item 100).

    Round 95 proved the upper-bound direction of the general peak
    theorem (`execPartial_done_mono`: a larger cap never turns a
    `.done` into a trap) and named the missing piece: a
    peak-attainment lemma — the run really reaches the peak. This
    file proves it on the formula side, in full generality over
    all instruction lists: the peak of a non-empty list is the
    running depth of one of its non-empty prefixes.

    `peakDepth_attained`: for `l ≠ []` there is a non-empty prefix
    `p` of `l` with `depthAfter p = peakDepth l`. Proof is by
    induction on `l`, following the right-reading recursion of
    `peakDepth` (`CompileDepthTail.lean`): the peak of `i :: is`
    is the deeper of the first instruction's own effect and that
    effect plus the peak of the rest; in the first case the
    attaining prefix is `[i]`, in the second it is `i :: p` for
    the prefix `p` attaining the peak of `is`.

    D's peak is pinned at its attaining prefix: the first five
    instructions of D run to depth 3, which is `peakDepth codeD`
    (`codeD_peak`, lane 1 round 103). Note the peak is NOT the
    final depth (`depthAfter codeD = 1`): attainment is about an
    interior prefix, which is exactly what the exactness
    direction of the general peak theorem needs — at cap
    `peak - 1` the push that reaches the peak is refused.

    Still NOT proved: the execution-side exactness (a run at cap
    `peak - 1` traps). That needs the stack-length tracking
    lemma — the stack length after executing a prefix equals its
    `depthAfter` — which is open. No `src/` change, no verifier
    or trust-boundary change. No `sorry` / `admit`.
-/

/-- The peak of a non-empty instruction list is attained by one of
    its non-empty prefixes. -/
theorem peakDepth_attained {l : List Instr} (hl : l ≠ []) :
    ∃ p : List Instr, p ≠ [] ∧ p <+: l ∧ depthAfter p = peakDepth l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i is ih =>
    cases is with
    | nil =>
      refine ⟨[i], by simp, ⟨[], rfl⟩, ?_⟩
      simp [depthAfter, peakDepth]
    | cons j js =>
      have hne : j :: js ≠ [] := by simp
      obtain ⟨p, hpne, ⟨t, ht⟩, hp⟩ := ih hne
      by_cases h : instrDelta i ≤ instrDelta i + peakDepth (j :: js)
      · refine ⟨i :: p, by simp, ⟨t, ?_⟩, ?_⟩
        · simp [ht]
        · rw [show peakDepth (i :: j :: js)
              = max (instrDelta i) (instrDelta i + peakDepth (j :: js)) from rfl]
          show instrDelta i + depthAfter p = max (instrDelta i) (instrDelta i + peakDepth (j :: js))
          omega
      · have h' : instrDelta i + peakDepth (j :: js) ≤ instrDelta i := by omega
        refine ⟨[i], by simp, ⟨j :: js, rfl⟩, ?_⟩
        rw [show peakDepth (i :: j :: js)
            = max (instrDelta i) (instrDelta i + peakDepth (j :: js)) from rfl]
        have hd : depthAfter [i] = instrDelta i := by simp [depthAfter]
        omega

/-- D's peak (3) is attained at its 5-instruction prefix
    `[pushInt 1, pushInt 2, .add, pushInt 3, pushInt 4]`: the
    running depths are 1, 2, 1, 2, 3. -/
theorem peakDepth_attained_D_prefix :
    depthAfter [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4] = 3 := by
  decide

/-- That prefix is a prefix of D's code (the remaining tail is
    `[.add, .add]`). -/
theorem peakDepth_attained_D_prefix_is_prefix :
    [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4] <+: codeD :=
  ⟨[.add, .add], rfl⟩

/-- D's peak is attained: the general theorem applied to D. -/
theorem peakDepth_attained_D :
    ∃ p : List Instr, p ≠ [] ∧ p <+: codeD ∧ depthAfter p = peakDepth codeD :=
  peakDepth_attained (by decide)

/-- Summary: the peak-attainment lemma plus D's attaining prefix. -/
theorem peakAttainment96 :
    (∀ {l : List Instr}, l ≠ [] →
      ∃ p : List Instr, p ≠ [] ∧ p <+: l ∧ depthAfter p = peakDepth l)
      ∧ depthAfter [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4] = 3 :=
  ⟨peakDepth_attained, peakDepth_attained_D_prefix⟩

#print axioms peakDepth_attained
#print axioms peakDepth_attained_D
#print axioms peakAttainment96
