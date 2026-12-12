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

One limit is stated, not hidden.  `restoreState` is the designed
admission point for saved states, but `tick` / `runQuanta` /
`runBudget` still accept any `KernelState` by design (they are the
execution engine, not an admission boundary), and `KernelState`'s
constructor is public, so a host that bypasses the entry can still
feed an unchecked state to the engine; the gate is the host's use of
the entry, and the unchecked paths are enumerated in
`spec/KERNEL.md`.  What is proved here is that a state admitted by
the entry stays admitted while it runs: `Restored` is preserved by
`tick` (`restored_tick`), hence by any number of ticks
(`restored_runTicks`) and by a budget-capped run (`restored_runBudget`),
so `runRestored` never leaves the checked class.  The proof-side
predicates (`checkRestore`, `checkRestoreBoot`) state the same
conjuncts as `restoreCheckBase` / `restoreCheck` here, in the same
order; `checkRestore` is the proof-side name for the boot-independent
part and lane 5 keeps it as a thin wrapper onto `restoreCheckBase`.
Their definitional link to this function (`restoreCheck cfg st =
checkRestoreBoot cfg.capacity cfg.maxChannels st`, expected by `rfl`)
is closed by lane 5 in `proofs/AxiomProofs/RestoreReason.lean`
(`restoreCheck_eq_checkRestoreBoot`), so this module does not reuse
those theorems and the duplication is flagged in `spec/KERNEL.md`.
-/

namespace AxiomVM.Kernel

/-- Trusted boot configuration, supplied separately from the saved
    state.  The saved state's own `capacity` / `maxChannels` never
    overwrite these values: restore refuses any mismatch. -/
structure BootConfig where
  capacity : Nat
  maxChannels : Nat
deriving DecidableEq

/-- The boot-independent part of the restore check (thread 11
    seq 132, stage 1): `checkBoot` plus history uniqueness, every
    queued value packable, and the channel-entry bound.  This is the
    single home of the conjuncts shared with the proof-side
    `checkRestore` (`proofs/AxiomProofs/RestoreCheck.lean`; lane 5
    keeps that name as a thin wrapper onto this definition).  The
    boot-configuration match is defined once on top, in
    `restoreCheck`.  All parts are finite scans of the candidate
    state. -/
def restoreCheckBase (st : KernelState) : Bool :=
  checkBoot st
    && decide (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup
    && st.boxes.all (fun e => e.2.all (fun v => (packValue v).isSome))
    && decide (st.boxes.length ≤ st.maxChannels)

/-- The full restore check, in the boot configuration's numbers:
    `restoreCheckBase` plus equality of the saved limits with the
    trusted boot configuration. -/
def restoreCheck (cfg : BootConfig) (st : KernelState) : Bool :=
  restoreCheckBase st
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

/-- Admission is sound for the boot-independent part: a state
    passing `restoreCheckBase` satisfies the boot invariant,
    wire-formedness, history uniqueness and the channel-entry
    bound. -/
theorem restoreCheckBase_sound {st : KernelState}
    (h : restoreCheckBase st = true) :
    BootWellFormed st ∧ WireFormed st ∧
      (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup ∧
      st.boxes.length ≤ st.maxChannels := by
  simp only [restoreCheckBase, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hhist⟩, hall⟩, hlen⟩ := h
  refine ⟨checkBoot_sound hb, ?_, hhist, hlen⟩
  intro chan v hv
  obtain ⟨e, he, hve⟩ := queueOf_mem_entry hv
  have := List.all_eq_true.mp (List.all_eq_true.mp hall e he) v hve
  exact this

/-- Admission is sound: a state passing the full restore check
    satisfies the restored-state guarantees. -/
theorem restoreCheck_sound {cfg : BootConfig} {st : KernelState}
    (h : restoreCheck cfg st = true) : Restored cfg st := by
  simp only [restoreCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbase, hcap⟩, hch⟩ := h
  obtain ⟨hboot, hwire, hhist, hlen⟩ := restoreCheckBase_sound hbase
  exact ⟨hboot, hwire, hhist, hch ▸ hlen, hcap, hch⟩

/-- Conditional preservation by `sendMsg` (lane 2 round 61,
    astra seq397 §2 save-lemma classification): `sendMsg` keeps a
    `restoreCheck`-true state checked provided the sent value packs
    (`(packValue v).isSome`). Without that premise preservation
    fails: `sendMsg` of `.nat (2 ^ 64)` succeeds and breaks the
    packability conjunct (pinned as `sendMsg_breaks_restoreCheck`
    in `tests/SameSessionConnection.lean`). This is the exact
    dividing premise — `sendWire` enforces it by construction, and
    the unconditional save-lemma for `sendMsg` does not hold. -/
theorem sendMsg_preserves_restoreCheck_of_packable {cfg : BootConfig}
    {st st' : KernelState} {pid chan : Nat} {v : Value}
    (hpack : (packValue v).isSome = true)
    (hr : restoreCheck cfg st = true)
    (h : sendMsg st pid chan v = some st') :
    restoreCheck cfg st' = true := by
  simp only [restoreCheck, restoreCheckBase, Bool.and_eq_true,
    decide_eq_true_eq] at hr ⊢
  obtain ⟨⟨⟨⟨⟨hboot, hhist⟩, hall⟩, hlen⟩, hcap⟩, hch⟩ := hr
  obtain ⟨hnodupR, hnodupB, hstack, hentry, hdisj, hbound⟩ :=
    of_decide_eq_true hboot
  obtain ⟨hq, hready, hfin, htrap⟩ := sendMsg_queue h
  obtain ⟨hqlen, hcap'⟩ := sendMsg_queue_length_le h
  obtain ⟨hboxlen, hmax'⟩ := sendMsg_boxes_length_le h
  have hst' : st' =
      { st with boxes := setQueue st.boxes chan (queueOf st.boxes chan ++ [v]) } := by
    unfold sendMsg at h
    cases hfind : findProcess st.ready pid with
    | none => simp [hfind] at h
    | some p =>
        simp only [hfind] at h
        split at h
        · injection h with h; exact h.symm
        · simp at h
  have hboxes : st'.boxes =
      setQueue st.boxes chan (queueOf st.boxes chan ++ [v]) := by rw [hst']
  have hmaxCaps : st'.maxCaps = st.maxCaps := by rw [hst']
  have hnodupB' : (st'.boxes.map Prod.fst).Nodup := by
    rw [hboxes]; exact setQueue_chan_nodup chan _ hnodupB
  have hboot' : checkBoot st' = true := by
    unfold checkBoot
    rw [decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hready]; exact hnodupR
    · exact hnodupB'
    · intro p hp; rw [hready] at hp; exact hstack p hp
    · intro e he
      rw [hboxes] at he
      unfold setQueue at he
      rw [List.mem_append] at he
      rcases he with he | he
      · have heSt : e ∈ st.boxes := (List.mem_filter.mp he).1
        rw [hcap']
        exact hentry e heSt
      · simp only [List.mem_singleton] at he
        subst he
        have hqeq : queueOf st'.boxes chan =
            queueOf st.boxes chan ++ [v] := by
          rw [hboxes]; exact queueOf_setQueue_same _ _ _
        rw [← hqeq, hcap']
        exact hqlen
    · intro p hp; rw [hready] at hp; rw [hfin, htrap]; exact hdisj p hp
    · intro p hp; rw [hready] at hp; rw [hmaxCaps]; exact hbound p hp
  refine ⟨⟨⟨⟨⟨hboot', ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hfin, htrap]; exact hhist
  · rw [List.all_eq_true]
    intro e he
    rw [hboxes] at he
    unfold setQueue at he
    rw [List.mem_append] at he
    rcases he with he | he
    · have heSt : e ∈ st.boxes := (List.mem_filter.mp he).1
      have hallE := List.all_eq_true.mp hall e heSt
      rw [List.all_eq_true]
      intro v' hv'
      exact List.all_eq_true.mp hallE v' hv'
    · simp only [List.mem_singleton] at he
      subst he
      rw [List.all_eq_true]
      intro v' hv'
      rw [List.mem_append] at hv'
      rcases hv' with hv' | hv'
      · obtain ⟨e₀, he₀, hv₀⟩ := queueOf_mem_entry hv'
        have hallE := List.all_eq_true.mp hall e₀ he₀
        exact List.all_eq_true.mp hallE v' hv₀
      · simp only [List.mem_singleton] at hv'
        subst hv'
        exact hpack
  · rw [hmax']; exact hboxlen
  · rw [hcap']; exact hcap
  · rw [hmax']; exact hch

#print axioms sendMsg_preserves_restoreCheck_of_packable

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

/-! ## Session-bound restore execution (prototype, astra seq346 #6) -/

/-- Prototype (not a wired entry): run a checked restored state only
    when its configuration matches the boot-fixed session
    configuration.  Cross-config evidence is refused (`none`).
    The real entry change needs Ren approval (astra seq346 #6);
    this prototype only fixes the acceptance condition
    (`rs.cfg = bootCfg`) as a definition, so lane 2's design
    (option A in `spec/KERNEL.md`) can be stated precisely.
    The session itself (a value holding `bootCfg` through which
    all state changes go) is not modelled here; new-boot and
    restore evidence are not yet distinguished. -/
def runRestoredSession (bootCfg : BootConfig) (quantum ticks budget : Nat)
    (rs : RestoredState) : Option (KernelState × Nat) :=
  if rs.cfg = bootCfg then some (runRestored quantum ticks budget rs) else none

/-- Cross-config evidence is refused by the session entry. -/
theorem runRestoredSession_none_of_cfg_ne {bootCfg : BootConfig}
    {quantum ticks budget : Nat} {rs : RestoredState}
    (h : rs.cfg ≠ bootCfg) :
    runRestoredSession bootCfg quantum ticks budget rs = none := by
  unfold runRestoredSession
  rw [ite_eq_right h]

/-- Matching-config evidence runs exactly as `runRestored` does. -/
theorem runRestoredSession_some_of_cfg_eq {bootCfg : BootConfig}
    {quantum ticks budget : Nat} {rs : RestoredState}
    (h : rs.cfg = bootCfg) :
    runRestoredSession bootCfg quantum ticks budget rs =
      some (runRestored quantum ticks budget rs) := by
  unfold runRestoredSession
  rw [ite_eq_left h]

/-! ## Preservation of `Restored` across ticks -/

/-- A tick keeps ready pids disjoint from history: the head pid was
    already disjoint before the tick, and every other ready pid is
    untouched.  Ready uniqueness (`WellFormed`) is needed for the
    done/trapped cases, where the head pid joins history. -/
theorem tick_pidDisjoint {quantum : Nat} {st : KernelState}
    (hwf : WellFormed st) (hd : PidDisjoint st) :
    PidDisjoint (tick quantum st) := by
  obtain ⟨hnodup, -, -, -⟩ := hwf
  unfold tick
  cases hready : st.ready with
  | nil => exact hd
  | cons p rest =>
      have hp : p ∈ st.ready := by rw [hready]; exact List.mem_cons_self ..
      have hpf := hd p hp
      have hrestnodup : (rest.map Process.pid).Nodup := by
        rw [hready] at hnodup
        simp only [List.map_cons, List.nodup_cons] at hnodup
        exact hnodup.2
      have hprest : p.pid ∉ rest.map Process.pid := by
        rw [hready] at hnodup
        simp only [List.map_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      cases hrun : execPartial p.maxStack p.env quantum p.code p.stack with
      | done s u =>
          simp only [hrun]
          intro q hq
          have hqready : q ∈ st.ready := by
            rw [hready]; exact List.mem_cons_of_mem _ hq
          have hqdis := hd q hqready
          have hqne : q.pid ≠ p.pid := by
            intro hcontra
            exact hprest (hcontra ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
          refine ⟨?_, hqdis.2⟩
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hqne, hqdis.1⟩
      | trapped t u =>
          simp only [hrun]
          intro q hq
          have hqready : q ∈ st.ready := by
            rw [hready]; exact List.mem_cons_of_mem _ hq
          have hqdis := hd q hqready
          have hqne : q.pid ≠ p.pid := by
            intro hcontra
            exact hprest (hcontra ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
          refine ⟨hqdis.1, ?_⟩
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hqne, hqdis.2⟩
      | suspended code s u =>
          simp only [hrun]
          intro q hq
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · have hqready : q ∈ st.ready := by
              rw [hready]; exact List.mem_cons_of_mem _ hq
            exact hd q hqready
          · have hpid : q.pid = p.pid := by
              rw [hq]
            rw [hpid]
            exact hpf

/-- A tick keeps history unique: the only pid that can join history
    is the head pid, which `PidDisjoint` already keeps out of it.
    This mirrors `historyFresh_tick` in
    `proofs/AxiomProofs/RestoreCheck.lean`, but from the admission
    invariant (`WellFormed` + `PidDisjoint`) instead of `PidsFresh`,
    so it lives on the src side. -/
theorem restored_history_tick {quantum : Nat} {st : KernelState}
    (hwf : WellFormed st) (hd : PidDisjoint st)
    (h : (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup) :
    ((tick quantum st).finished.map Prod.fst
      ++ (tick quantum st).trapped.map Prod.fst).Nodup := by
  obtain ⟨hnodup, -, -, -⟩ := hwf
  unfold tick
  cases hready : st.ready with
  | nil => exact h
  | cons p rest =>
      have hp : p ∈ st.ready := by rw [hready]; exact List.mem_cons_self ..
      have hpf := hd p hp
      cases hrun : execPartial p.maxStack p.env quantum p.code p.stack with
      | done s u =>
          simp only [hrun, List.map_cons, List.cons_append, List.nodup_cons,
            List.mem_append, not_or]
          exact ⟨⟨hpf.1, hpf.2⟩, h⟩
      | trapped t u =>
          simp only [hrun, List.map_cons]
          refine (List.perm_middle).nodup_iff.mpr ?_
          rw [List.nodup_cons, List.mem_append, not_or]
          exact ⟨⟨hpf.1, hpf.2⟩, h⟩
      | suspended code s u =>
          simp only [hrun]
          exact h

/-- A restored state stays restored after one tick: the boot
    invariant, wire-formedness and history uniqueness are all
    preserved, and the limits never change under the scheduler. -/
theorem restored_tick {cfg : BootConfig} {st : KernelState} (k : Nat)
    (h : Restored cfg st) : Restored cfg (tick k st) := by
  refine ⟨⟨tick_wellFormed h.boot.1,
    tick_pidDisjoint h.boot.1 h.boot.2.1,
    tick_capsBounded h.boot.2.2⟩,
    tick_wireFormed k h.wire,
    restored_history_tick h.boot.1 h.boot.2.1 h.history, ?_, ?_, ?_⟩
  · rw [tick_boxes]; exact h.channels
  · rw [tick_capacity]; exact h.capacity
  · rw [tick_maxChannels]; exact h.maxChannels

/-- A restored state stays restored after any number of ticks. -/
theorem restored_runTicks {cfg : BootConfig} (quantum : Nat) :
    ∀ (n : Nat) {st : KernelState},
      Restored cfg st → Restored cfg (runTicks quantum n st)
  | 0, _, h => h
  | n + 1, _, h => restored_runTicks quantum n (restored_tick quantum h)

/-- A restored state stays restored after a budget-capped run. -/
theorem restored_runBudget {cfg : BootConfig} (quantum : Nat) :
    ∀ (ticks budget : Nat) {st : KernelState}, Restored cfg st →
      Restored cfg (runBudget quantum ticks budget st).1 := by
  intro ticks
  induction ticks with
  | zero => intro budget st h; exact h
  | succ ticks ih =>
      intro budget st h
      cases budget with
      | zero => exact h
      | succ budget =>
          have h' := ih (budget + 1
              - tickUsed (min quantum (budget + 1)) st)
            (restored_tick (min quantum (budget + 1)) h)
          simpa [runBudget] using h'

/-- The scheduler handoff never leaves the checked class: the state
    a `runRestored` run ends in still satisfies the restored-state
    guarantees, so it can be re-admitted without a fresh scan. -/
theorem runRestored_restored {quantum ticks budget : Nat}
    {rs : RestoredState} :
    Restored rs.cfg (runRestored quantum ticks budget rs).1 :=
  restored_runBudget quantum ticks budget rs.checked

end AxiomVM.Kernel
