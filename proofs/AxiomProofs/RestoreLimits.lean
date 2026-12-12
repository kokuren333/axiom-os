import AxiomProofs.ResumeProvenance

/-!
# Restore against all seven boot limits (lane 5, R20-1)

Lane 3 round 20, R20-1 (`spec/ANTITHESIS.md` item 14): the
boot-matched restore check `checkRestoreBoot` (fe9205a) compares only
`capacity` and `maxChannels` with the boot configuration.  The other
five kernel-fixed numbers (`maxProcesses`, `maxCode`, `maxEnv`,
`maxStackLimit`, `maxCaps`) are whatever the snapshot declares, so a
snapshot declaring `maxProcesses = 1000000` passes and later `spawn`s
admit processes the host's limits would refuse.  Ren's approval
(thread 11 seq 99 / seq 107) asked for "at least" the two.

A second gap is in the state itself: `checkBoot` does not check that
the snapshot lies within its own limits (total processes within
`maxProcesses`; each ready process's code, env and declared stack
bound within `maxCode` / `maxEnv` / `maxStackLimit`), although `spawn`
enforces these for every child it admits.

This file proposes the strengthened check; it does not change
`checkRestoreBoot` or lane 2's entry (`src/AxiomVM/Restore.lean`), and
wiring it is lane 2's call.

* `BootLimits`, `limitsOf`: the seven numbers as one record;
* `WithinLimits`: the snapshot lies within its own limits;
* `checkRestoreLimits b st = checkRestore st && limitsOf st = b && WithinLimits st`;
* `checkRestoreLimits_sound`, `checkRestoreLimits_boot` (it implies
  `checkRestoreBoot b.capacity b.maxChannels`);
* `tick_withinLimits`, `spawn_withinLimits`: scheduling and spawn keep
  `WithinLimits`, so a state reached from a booted state within its
  limits passes the extra part;
* `spawn_after_restore`: after a restore passing the check, a spawned
  child and the process count stay within the boot numbers.

Not covered: whether `admitBoot` should check `WithinLimits` too; the
other kernel operations (they do not change `ready`, limits or the
process count, but their preservation is not stated here).
-/

namespace AxiomVM.Kernel.RestoreLimits

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.ResumeProvenance

/-- The seven kernel-fixed numbers of a state. -/
structure BootLimits where
  capacity : Nat
  maxChannels : Nat
  maxProcesses : Nat
  maxCode : Nat
  maxEnv : Nat
  maxStackLimit : Nat
  maxCaps : Nat
deriving DecidableEq, Repr

def limitsOf (st : KernelState) : BootLimits :=
  ⟨st.capacity, st.maxChannels, st.maxProcesses, st.maxCode, st.maxEnv,
    st.maxStackLimit, st.maxCaps⟩

/-- The state lies within its own spawn limits. -/
def WithinLimits (st : KernelState) : Prop :=
  totalProcesses st ≤ st.maxProcesses ∧
    ∀ p ∈ st.ready, p.code.length ≤ st.maxCode ∧ p.env.length ≤ st.maxEnv ∧
      p.maxStack ≤ st.maxStackLimit

instance (st : KernelState) : Decidable (WithinLimits st) := by
  unfold WithinLimits; infer_instance

/-- Full restore check against all seven boot numbers. -/
def checkRestoreLimits (b : BootLimits) (st : KernelState) : Bool :=
  checkRestore st && decide (limitsOf st = b) && decide (WithinLimits st)

theorem checkRestoreLimits_sound {b : BootLimits} {st : KernelState}
    (h : checkRestoreLimits b st = true) :
    BootWellFormed st ∧ HistoryFresh st ∧ WireFormed st ∧
      st.boxes.length ≤ st.maxChannels ∧ limitsOf st = b ∧ WithinLimits st := by
  simp only [checkRestoreLimits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hl⟩, hw⟩ := h
  obtain ⟨hb, hh, hwf, hlen⟩ := checkRestore_sound hr
  exact ⟨hb, hh, hwf, hlen, hl, hw⟩

/-- The strengthened check implies the approved one. -/
theorem checkRestoreLimits_boot {b : BootLimits} {st : KernelState}
    (h : checkRestoreLimits b st = true) :
    checkRestoreBoot b.capacity b.maxChannels st = true := by
  simp only [checkRestoreLimits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hl⟩, -⟩ := h
  subst hl
  simp only [checkRestoreBoot, restoreCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hr, by simp [limitsOf]⟩, by simp [limitsOf]⟩

/-! ## The extra part holds along ordinary runs -/

theorem tick_withinLimits (quantum : Nat) {st : KernelState} (h : WithinLimits st) :
    WithinLimits (tick quantum st) := by
  obtain ⟨htot, hp⟩ := h
  obtain ⟨hmp, hmc, hme, hms, -⟩ := tick_spawnBounds quantum st
  have hcount := tick_count_preserved quantum st
  refine ⟨?_, fun q hq => ?_⟩
  · simp only [totalProcesses] at htot ⊢
    omega
  · rw [hmc, hme, hms]
    unfold tick at hq
    cases hready : st.ready with
    | nil => simp [hready] at hq
    | cons p rest =>
        have hrest : ∀ q ∈ rest, q.code.length ≤ st.maxCode ∧ q.env.length ≤ st.maxEnv ∧
            q.maxStack ≤ st.maxStackLimit := fun q hq => hp q (by simp [hready, hq])
        simp only [hready] at hq
        cases hrun : execPartial p.maxStack p.env quantum p.code p.stack with
        | done s u => simp only [hrun] at hq; exact hrest q hq
        | trapped t u => simp only [hrun] at hq; exact hrest q hq
        | suspended c s u =>
            simp only [hrun] at hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hrest q hq
            · simp only [List.mem_singleton] at hq
              subst hq
              have hpp := hp p (by simp [hready])
              obtain ⟨-, hc, -⟩ := execPartial_suspended_shape p.maxStack p.env quantum
                p.code p.stack s c u hrun
              refine ⟨?_, hpp.2.1, hpp.2.2⟩
              show c.length ≤ st.maxCode
              rw [hc, List.length_drop]
              exact Nat.le_trans (Nat.sub_le _ _) hpp.1

theorem spawn_withinLimits {parent child : Process} {st st' : KernelState}
    (hs : spawn parent child st = some st') (h : WithinLimits st) :
    WithinLimits st' := by
  have hreq := spawn_requires hs
  have htot := spawn_totalProcesses_le hs
  unfold spawn at hs
  split at hs
  · injection hs with hs
    subst hs
    refine ⟨htot, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact h.2 q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨hreq.2.2.2.2.2.2.2.2.1, hreq.2.2.2.2.2.2.2.2.2.1, hreq.2.2.2.2.2.2.2.2.2.2.1⟩
  · simp at hs

/-- After a restore that passed the check, a spawn stays within the
    boot numbers, not the snapshot's declared ones. -/
theorem spawn_after_restore {b : BootLimits} {parent child : Process}
    {st st' : KernelState} (hr : checkRestoreLimits b st = true)
    (hs : spawn parent child st = some st') :
    totalProcesses st' ≤ b.maxProcesses ∧ child.code.length ≤ b.maxCode ∧
      child.env.length ≤ b.maxEnv ∧ child.maxStack ≤ b.maxStackLimit ∧
      child.caps.length ≤ b.maxCaps := by
  obtain ⟨-, -, -, -, hl, -⟩ := checkRestoreLimits_sound hr
  have hreq := spawn_requires hs
  have htot := spawn_totalProcesses_le hs
  subst hl
  exact ⟨htot, hreq.2.2.2.2.2.2.2.2.1, hreq.2.2.2.2.2.2.2.2.2.1,
    hreq.2.2.2.2.2.2.2.2.2.2.1, hreq.2.2.2.2.2.2.2.2.2.2.2⟩

end AxiomVM.Kernel.RestoreLimits
