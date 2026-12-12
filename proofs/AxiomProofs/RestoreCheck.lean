import AxiomProofs.TickSlices
import AxiomVM.Restore

/-!
# History uniqueness and a full restore check (lane 5)

Two gaps around boot/restore admission, both stated and proved here
without changing any Kernel definition, `checkBoot`, `admitBoot` or the
verifier.

1. `PidsFresh` (TickSlices) does not ask the finished/trapped records
   to be unique per pid (`spec/ANTITHESIS.md` U-3).  `HistoryFresh`
   adds that, and every kernel operation preserves it: the only
   operation that writes history is `tick`, and it writes the head pid,
   which `PidsFresh` already keeps out of history.

2. A state accepted by `checkBoot` need not satisfy the two premises of
   `WellFormed.totalWireBytes_le` (thread 11 seq 93, astra): a queued
   value outside the wire range, or more channel entries than
   `maxChannels`.  `restoreCandidateA` / `restoreCandidateB` fix the
   two cases.  `checkRestore` is a *proposal*: `checkBoot` plus history
   uniqueness, wire-formedness and the channel-entry bound, with a
   soundness theorem giving the byte bound.  Whether restore should run
   this full check, or accept only states carrying evidence, is Ren's
   decision; nothing here wires it in.
-/

namespace AxiomVM.Kernel

open AxiomVM

/-! ## History uniqueness -/

/-- `PidsFresh`, and additionally each pid appears at most once across
    the finished and trapped records. -/
def HistoryFresh (st : KernelState) : Prop :=
  PidsFresh st ∧ (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup

theorem historyFresh_of_empty {st : KernelState}
    (hnd : (st.ready.map Process.pid).Nodup)
    (hf : st.finished = []) (ht : st.trapped = []) : HistoryFresh st :=
  ⟨pidsFresh_of_empty hnd hf ht, by simp [hf, ht]⟩

/-- Operations that leave both history lists as they were keep
    `HistoryFresh` as soon as they keep `PidsFresh`. -/
theorem historyFresh_of_same {st st' : KernelState} (h : HistoryFresh st)
    (hp : PidsFresh st') (hf : st'.finished = st.finished)
    (ht : st'.trapped = st.trapped) : HistoryFresh st' :=
  ⟨hp, by rw [hf, ht]; exact h.2⟩

theorem historyFresh_tick {st : KernelState} (h : HistoryFresh st) (k : Nat) :
    HistoryFresh (tick k st) := by
  refine ⟨pidsFresh_tick h.1 k, ?_⟩
  obtain ⟨⟨-, hf, ht⟩, hnd⟩ := h
  unfold tick
  cases hready : st.ready with
  | nil => exact hnd
  | cons q rest =>
      have hq : q ∈ st.ready := by rw [hready]; exact List.mem_cons_self ..
      have hqf : q.pid ∉ st.finished.map Prod.fst := by
        intro hm
        obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
        exact hf x hx q hq he
      have hqt : q.pid ∉ st.trapped.map Prod.fst := by
        intro hm
        obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
        exact ht x hx q hq he
      cases hx : execPartial q.maxStack q.env k q.code q.stack with
      | done s u =>
          simp only [hx, List.map_cons, List.cons_append, List.nodup_cons,
            List.mem_append, not_or]
          exact ⟨⟨hqf, hqt⟩, hnd⟩
      | trapped t u =>
          simp only [hx, List.map_cons]
          refine (List.perm_middle).nodup_iff.mpr ?_
          rw [List.nodup_cons, List.mem_append, not_or]
          exact ⟨⟨hqf, hqt⟩, hnd⟩
      | suspended code s u => simp only [hx]; exact hnd

theorem historyFresh_runQuanta :
    ∀ (ks : List Nat) {st : KernelState}, HistoryFresh st →
      HistoryFresh (runQuanta ks st)
  | [], _, h => h
  | k :: ks, _, h => historyFresh_runQuanta ks (historyFresh_tick h k)

theorem historyFresh_runBudget (quantum ticks budget : Nat) {st : KernelState}
    (h : HistoryFresh st) : HistoryFresh (runBudget quantum ticks budget st).1 := by
  obtain ⟨ks, hks⟩ := runBudget_eq_runQuanta quantum ticks budget st
  rw [hks]; exact historyFresh_runQuanta ks h

theorem historyFresh_spawn {parent child : Process} {st st' : KernelState}
    (h : HistoryFresh st) (hs : spawn parent child st = some st') :
    HistoryFresh st' := by
  refine historyFresh_of_same h (pidsFresh_spawn h.1 hs) ?_ ?_ <;>
  · unfold spawn at hs
    split at hs
    · injection hs with hs; subst hs; rfl
    · simp at hs

theorem historyFresh_sendMsg {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : HistoryFresh st) (hs : sendMsg st pid chan v = some st') :
    HistoryFresh st' := by
  refine historyFresh_of_same h (pidsFresh_sendMsg h.1 hs) ?_ ?_ <;>
  · unfold sendMsg at hs
    split at hs
    · split at hs
      · injection hs with hs; subst hs; rfl
      · simp at hs
    · simp at hs

theorem historyFresh_sendWire {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : HistoryFresh st) (hs : sendWire st pid chan v = some st') :
    HistoryFresh st' := by
  unfold sendWire at hs
  cases hp : packValue v with
  | none => simp [hp] at hs
  | some w =>
      simp only [hp, Option.bind_some] at hs
      exact historyFresh_sendMsg h hs

theorem historyFresh_recvMsg {st st' : KernelState} {pid chan : Nat} {v : Value}
    (h : HistoryFresh st) (hs : recvMsg st pid chan = some (v, st')) :
    HistoryFresh st' := by
  refine historyFresh_of_same h (pidsFresh_recvMsg h.1 hs) ?_ ?_ <;>
  · unfold recvMsg at hs
    split at hs
    · split at hs
      · split at hs
        · simp at hs
        · injection hs with hs; injection hs with _ hs; subst hs; rfl
      · simp at hs
    · simp at hs

theorem historyFresh_revokeCap {st : KernelState} (pid : Nat) (cap : Cap)
    (h : HistoryFresh st) : HistoryFresh (revokeCap st pid cap) :=
  historyFresh_of_same h (pidsFresh_revokeCap pid cap h.1) rfl rfl

theorem historyFresh_grantCap {st st' : KernelState} {src dst : Nat} {cap : Cap}
    (h : HistoryFresh st) (hs : grantCap st src dst cap = some st') :
    HistoryFresh st' := by
  refine historyFresh_of_same h (pidsFresh_grantCap h.1 hs) ?_ ?_ <;>
  · unfold grantCap at hs
    split at hs
    · split at hs
      · injection hs with hs; subst hs; rfl
      · simp at hs
    · simp at hs

/-- The boot invariant already gives `PidsFresh`: ready nodup comes
    from `WellFormed`, disjointness from history from `PidDisjoint`. -/
theorem pidsFresh_of_bootWellFormed {st : KernelState} (h : BootWellFormed st) :
    PidsFresh st := by
  obtain ⟨⟨hnd, -, -, -⟩, hdis, -⟩ := h
  refine ⟨hnd, ?_, ?_⟩
  · intro x hx p hp he
    exact (hdis p hp).1 (he ▸ List.mem_map_of_mem hx)
  · intro x hx p hp he
    exact (hdis p hp).2 (he ▸ List.mem_map_of_mem hx)

/-! ## Restore candidates that `checkBoot` accepts (thread 11 seq 93) -/

/-- One channel, one queued value outside the wire range. -/
def restoreCandidateA : KernelState :=
  { ready := [], finished := [], trapped := [], boxes := [(0, [.nat (2 ^ 64)])],
    capacity := 1, maxChannels := 1 }

/-- Every value encodable, but two channel entries with `maxChannels = 1`. -/
def restoreCandidateB : KernelState :=
  { ready := [], finished := [], trapped := [],
    boxes := [(0, [.nat 0]), (1, [.nat 0])], capacity := 1, maxChannels := 1 }

theorem checkBoot_restoreCandidateA : checkBoot restoreCandidateA = true := by decide

theorem not_wireFormed_restoreCandidateA : ¬ WireFormed restoreCandidateA := by
  intro h
  have := h 0 (.nat (2 ^ 64)) (by simp [restoreCandidateA, queueOf])
  simp [packValue] at this

theorem checkBoot_restoreCandidateB : checkBoot restoreCandidateB = true := by decide

theorem wireFormed_restoreCandidateB : WireFormed restoreCandidateB := by
  intro c v hv
  simp only [restoreCandidateB, queueOf] at hv
  split at hv <;> split at hv <;> simp_all [packValue] <;> omega

/-- The byte bound of `WellFormed.totalWireBytes_le` fails for an
    admitted state: 18 bytes against `9 * maxChannels * capacity = 9`. -/
theorem restoreCandidateB_exceeds :
    ¬ restoreCandidateB.boxes.length ≤ restoreCandidateB.maxChannels
      ∧ totalWireBytes restoreCandidateB.boxes = 18
      ∧ 9 * restoreCandidateB.maxChannels * restoreCandidateB.capacity = 9 := by
  decide

/-- So no theorem can derive the byte bound from `checkBoot` alone. -/
theorem checkBoot_not_bytes_bound :
    ¬ ∀ st : KernelState, checkBoot st = true →
      totalWireBytes st.boxes ≤ 9 * st.maxChannels * st.capacity := by
  intro h
  have := h restoreCandidateB checkBoot_restoreCandidateB
  rw [restoreCandidateB_exceeds.2.1, restoreCandidateB_exceeds.2.2] at this
  omega

/-! ## Proposal: a full restore check (not wired) -/

/-- `checkBoot` plus history uniqueness, every queued value encodable,
    and the channel-entry bound.  All parts are finite scans of the
    candidate state.  Thread 11 seq 132/143 step 2: a thin wrapper onto
    lane 2's implementation-side `restoreCheckBase`
    (`src/AxiomVM/Restore.lean`), which is the single home of these
    conjuncts; the name and every theorem below are kept.
    `admitBoot` is unchanged. -/
def checkRestore (st : KernelState) : Bool :=
  restoreCheckBase st

/-- Every value of `queueOf` sits in some channel entry.  Kept as a
    name; the proof is lane 2's `queueOf_mem_entry` (the duplicate was
    flagged in `spec/KERNEL.md`). -/
theorem exists_entry_of_mem_queueOf {v : Value} {boxes : Mailboxes} {chan : Nat}
    (hv : v ∈ queueOf boxes chan) : ∃ e ∈ boxes, v ∈ e.2 :=
  queueOf_mem_entry hv

theorem checkRestore_sound {st : KernelState} (h : checkRestore st = true) :
    BootWellFormed st ∧ HistoryFresh st ∧ WireFormed st
      ∧ st.boxes.length ≤ st.maxChannels := by
  simp only [checkRestore, restoreCheckBase, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hhist⟩, hall⟩, hlen⟩ := h
  have hboot := checkBoot_sound hb
  refine ⟨hboot, ⟨pidsFresh_of_bootWellFormed hboot, hhist⟩, ?_, hlen⟩
  intro chan v hv
  have hmem := exists_entry_of_mem_queueOf hv
  obtain ⟨e, he, hve⟩ := hmem
  have := List.all_eq_true.mp (List.all_eq_true.mp hall e he) v hve
  exact this

/-- What the proposal buys: an admitted state meets the byte bound. -/
theorem checkRestore_bytes_le {st : KernelState} (h : checkRestore st = true) :
    totalWireBytes st.boxes ≤ 9 * st.maxChannels * st.capacity := by
  obtain ⟨⟨hwf, -, -⟩, -, hw, hlen⟩ := checkRestore_sound h
  exact hwf.totalWireBytes_le hw hlen

theorem checkRestore_restoreCandidateA : checkRestore restoreCandidateA = false := by
  decide

theorem checkRestore_restoreCandidateB : checkRestore restoreCandidateB = false := by
  decide


/-! ### Host limits (Lane 3 R19-1)

`checkRestore_bytes_le` bounds the bytes by the candidate's own
`capacity` and `maxChannels`, so a snapshot that declares large limits
passes with large queues.  `checkRestoreAt cap ch` also demands that the
declared limits are within the host's, and then the bound is in the
host's numbers.  Still a proposal: nothing calls it. -/

def checkRestoreAt (cap ch : Nat) (st : KernelState) : Bool :=
  checkRestore st && decide (st.capacity ≤ cap) && decide (st.maxChannels ≤ ch)

theorem checkRestoreAt_sound {cap ch : Nat} {st : KernelState}
    (h : checkRestoreAt cap ch st = true) :
    checkRestore st = true ∧ st.capacity ≤ cap ∧ st.maxChannels ≤ ch := by
  simpa [checkRestoreAt, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-- The byte bound in the host's limits. -/
theorem checkRestoreAt_bytes_le {cap ch : Nat} {st : KernelState}
    (h : checkRestoreAt cap ch st = true) :
    totalWireBytes st.boxes ≤ 9 * ch * cap := by
  obtain ⟨hr, hc, hm⟩ := checkRestoreAt_sound h
  have hb := checkRestore_bytes_le hr
  have h1 : 9 * st.maxChannels * st.capacity ≤ 9 * ch * cap :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 hm) hc
  exact Nat.le_trans hb h1

/-- The channel count is within the host's limit too. -/
theorem checkRestoreAt_channels_le {cap ch : Nat} {st : KernelState}
    (h : checkRestoreAt cap ch st = true) : st.boxes.length ≤ ch := by
  obtain ⟨hr, -, hm⟩ := checkRestoreAt_sound h
  obtain ⟨-, -, -, hlen⟩ := checkRestore_sound hr
  exact Nat.le_trans hlen hm

/-! ### Matching the boot configuration (thread 11 seq 99, Ren's approval)

The approved restore path compares the candidate's limits with a
trusted boot configuration given separately, and refuses any mismatch
(the saved values never overwrite the boot values).  `checkRestoreBoot`
is that comparison on top of `checkRestore`; the byte bound is then in
the boot configuration's numbers.  The checked type and the entry point
are lane 2's (seq 99 item 1); these theorems are stated so that any
entry that establishes `checkRestoreBoot` can reuse them.

Since thread 11 seq 132/143 step 2, `checkRestoreBoot` is a thin
wrapper onto lane 2's `restoreCheck` with the boot numbers packed as a
`BootConfig`; it unfolds to `checkRestore st` and the two equalities,
in the same order as before (`tests/RestoreSurface.lean` pins this). -/

def checkRestoreBoot (bootCap bootCh : Nat) (st : KernelState) : Bool :=
  restoreCheck ⟨bootCap, bootCh⟩ st

theorem checkRestoreBoot_sound {bootCap bootCh : Nat} {st : KernelState}
    (h : checkRestoreBoot bootCap bootCh st = true) :
    BootWellFormed st ∧ HistoryFresh st ∧ WireFormed st ∧
      st.boxes.length ≤ bootCh ∧ st.capacity = bootCap ∧ st.maxChannels = bootCh := by
  simp only [checkRestoreBoot, restoreCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hc⟩, hm⟩ := h
  obtain ⟨hb, hh, hw, hlen⟩ := checkRestore_sound hr
  exact ⟨hb, hh, hw, hm ▸ hlen, hc, hm⟩

/-- The byte bound in the boot configuration's numbers. -/
theorem checkRestoreBoot_bytes_le {bootCap bootCh : Nat} {st : KernelState}
    (h : checkRestoreBoot bootCap bootCh st = true) :
    totalWireBytes st.boxes ≤ 9 * bootCh * bootCap := by
  obtain ⟨-, -, -, -, hc, hm⟩ := checkRestoreBoot_sound h
  have hb := checkRestore_bytes_le (st := st) (by
    simp only [checkRestoreBoot, restoreCheck, Bool.and_eq_true] at h; exact h.1.1)
  rw [hm, hc] at hb
  exact hb

/-- Matching is stricter than the bound check: it implies `checkRestoreAt`. -/
theorem checkRestoreAt_of_boot {bootCap bootCh : Nat} {st : KernelState}
    (h : checkRestoreBoot bootCap bootCh st = true) :
    checkRestoreAt bootCap bootCh st = true := by
  simp only [checkRestoreBoot, restoreCheck, checkRestoreAt, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hr, hc⟩, hm⟩ := h
  exact ⟨⟨hr, Nat.le_of_eq hc⟩, Nat.le_of_eq hm⟩

end AxiomVM.Kernel
