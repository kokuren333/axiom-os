import AxiomVM.Kernel

/-!
# Restore entry with a checked type (lane 2)

Thread 11 seq 99: Ren approved the restore path as full inspection at
restore (案A) + a checked type (案C) + matching against a trusted boot
configuration.  Lane 5 (`proofs/AxiomProofs/RestoreCheck.lean`) proved
the check predicates and the byte bound in the boot configuration's
numbers (`checkRestoreBoot`, `checkRestoreBoot_sound`,
`checkRestoreBoot_bytes_le`); this module is lane 2's part: the boot
configuration as a separate trusted input, the checked type that
carries the evidence from restore to first execution, and the single
restore entry the host uses to admit a saved state.

The entry never hands an unchecked candidate to the scheduler: it
returns `none` on any mismatch or failed check, and the only way to
obtain a `RestoredState` is through `restoreState`.  The scheduler
entries take the checked type, not a raw `KernelState`.

Two limits are stated, not hidden.  First, the proof-side
predicates (`checkRestore`, `checkRestoreBoot`) state the same
conjuncts as `restoreCheck` here, in the same order; their
definitional link to this function (`restoreCheck cfg st =
checkRestoreBoot cfg.capacity cfg.maxChannels st`, expected by `rfl`)
is a one-line follow-up for the proofs side, not proved here, so
this module does not reuse those theorems and the duplication is
flagged in `spec/KERNEL.md` for lane 5 to close.  Second,
`restoreState` is the designed admission point for saved states, but
`tick` / `runQuanta` / `runBudget` still accept any `KernelState` by
design (they are the execution engine, not an admission boundary),
and `KernelState`'s constructor is public, so a host that bypasses
the entry can still feed an unchecked state to the engine; the gate
is the host's use of the entry, and the unchecked paths are
enumerated in `spec/KERNEL.md`.  Preservation of `Restored` across
ticks is likewise not proved here (the pieces exist:
`tick_wellFormed`, `tick_wireFormed`, `tick_capsBounded`,
`tick_capacity`, `tick_maxChannels`, `tick_boxes`, and
`historyFresh_tick` in `proofs/AxiomProofs/RestoreCheck.lean`).
-/

namespace AxiomVM.Kernel

/-- Trusted boot configuration, supplied separately from the saved
    state.  The saved state's own `capacity` / `maxChannels` never
    overwrite these values: restore refuses any mismatch. -/
structure BootConfig where
  capacity : Nat
  maxChannels : Nat

/-- The full restore check, in the boot configuration's numbers:
    `checkBoot` plus history uniqueness, every queued value
    packable, the channel-entry bound, and equality of the saved
    limits with the trusted boot configuration.  All parts are finite
    scans of the candidate state. -/
def restoreCheck (cfg : BootConfig) (st : KernelState) : Bool :=
  checkBoot st
    && decide (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup
    && st.boxes.all (fun e => e.2.all (fun v => (packValue v).isSome))
    && decide (st.boxes.length ≤ st.maxChannels)
    && decide (st.capacity = cfg.capacity)
    && decide (st.maxChannels = cfg.maxChannels)

/-- Every value of `queueOf` sits in some channel entry. -/
theorem queueOf_mem_entry {v : Value} :
    ∀ {boxes : Mailboxes} {chan : Nat}, v ∈ queueOf boxes chan →
      ∃ e ∈ boxes, v ∈ e.2
  | [], _, hv => by simp [queueOf] at hv
  | e :: rest, chan, hv => by
      simp only [queueOf] at hv
      split at hv
      · rcases List.mem_append.mp hv with hv | hv
        · exact ⟨e, List.mem_cons_self .., hv⟩
        · obtain ⟨e', he', hv'⟩ := queueOf_mem_entry hv
          exact ⟨e', List.mem_cons_of_mem _ he', hv'⟩
      · obtain ⟨e', he', hv'⟩ := queueOf_mem_entry hv
        exact ⟨e', List.mem_cons_of_mem _ he', hv'⟩

/-- What a restored state guarantees, in the boot configuration's
    numbers: the boot invariant, wire-formedness, history
    uniqueness, the channel-entry bound against the boot
    configuration, and equality of the saved limits with it. -/
structure Restored (cfg : BootConfig) (st : KernelState) : Prop where
  boot : BootWellFormed st
  wire : WireFormed st
  history : (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup
  channels : st.boxes.length ≤ cfg.maxChannels
  capacity : st.capacity = cfg.capacity
  maxChannels : st.maxChannels = cfg.maxChannels

/-- Admission is sound: a state passing the full restore check
    satisfies the restored-state guarantees. -/
theorem restoreCheck_sound {cfg : BootConfig} {st : KernelState}
    (h : restoreCheck cfg st = true) : Restored cfg st := by
  simp only [restoreCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hhist⟩, hall⟩, hlen⟩, hcap⟩, hch⟩ := h
  refine ⟨checkBoot_sound hb, ?_, hhist, hch ▸ hlen, hcap, hch⟩
  intro chan v hv
  obtain ⟨e, he, hve⟩ := queueOf_mem_entry hv
  have := List.all_eq_true.mp (List.all_eq_true.mp hall e he) v hve
  exact this

/-- The byte bound in the boot configuration's numbers: all queued
    frames together serialize to at most
    `9 * maxChannels * capacity` bytes of the trusted configuration. -/
theorem restored_bytes_le {cfg : BootConfig} {st : KernelState}
    (h : Restored cfg st) :
    totalWireBytes st.boxes ≤ 9 * cfg.maxChannels * cfg.capacity := by
  have hb := h.boot.1.totalWireBytes_le h.wire (h.maxChannels ▸ h.channels)
  rw [h.maxChannels, h.capacity] at hb
  exact hb

/-- A state that passed the full restore check against a trusted
    boot configuration, with the evidence carried in the type
    (案C).  Only `restoreState` constructs one; the scheduler-facing
    entries take this type, never a raw `KernelState`. -/
structure RestoredState where
  cfg : BootConfig
  st : KernelState
  checked : Restored cfg st

/-- Restore entry (案A + 案C): inspect the whole candidate against
    the trusted boot configuration; refuse (`none`) on any mismatch
    or failed check, and never hand the unchecked candidate to the
    scheduler.  The saved state's limits never overwrite the boot
    configuration. -/
def restoreState (cfg : BootConfig) (st : KernelState) : Option RestoredState :=
  if h : restoreCheck cfg st = true then
    some ⟨cfg, st, restoreCheck_sound h⟩
  else none

/-- An admitted restore is the candidate state itself, under the
    boot configuration it was checked against, with the
    restored-state guarantees. -/
theorem restoreState_some {cfg : BootConfig} {st : KernelState}
    {rs : RestoredState} (h : restoreState cfg st = some rs) :
    rs.cfg = cfg ∧ rs.st = st ∧ Restored cfg st := by
  unfold restoreState at h
  by_cases hc : restoreCheck cfg st = true
  · rw [dite_eq_left hc] at h
    injection h with h
    subst h
    exact ⟨rfl, rfl, restoreCheck_sound hc⟩
  · rw [dite_eq_right hc] at h
    simp at h

/-- A failing check admits nothing. -/
theorem restoreState_none {cfg : BootConfig} {st : KernelState}
    (h : restoreCheck cfg st = false) : restoreState cfg st = none := by
  unfold restoreState
  rw [dite_eq_right (by simp [h])]

/-- Unwrap a checked restored state for the scheduler.  The only way
    to obtain a `RestoredState` is through `restoreState`, so this
    unwrap cannot be reached with an unchecked snapshot. -/
def admitRestored (rs : RestoredState) : KernelState := rs.st

theorem admitRestored_restored {rs : RestoredState} :
    Restored rs.cfg rs.st :=
  rs.checked

/-- The scheduler-facing handoff: only a checked restored state can
    start executing.  No re-scan per tick: the evidence travels in
    the type, and the first execution consumes the checked state
    directly. -/
def runRestored (quantum ticks budget : Nat) (rs : RestoredState) :
    KernelState × Nat :=
  runBudget quantum ticks budget rs.st

end AxiomVM.Kernel
