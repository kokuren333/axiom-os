import AxiomProofs.ResumeProvenance
import AxiomVM.Restore

/-!
# Why a restore was rejected (lane 5, thread 11 seq 107 open item)

Thread 11 seq 107 fixes the restore path (plan A + plan C, matched
against the boot configuration) and leaves open what a rejection
returns.  `checkRestoreBoot` and `checkRestoreFrom` answer only
`true`/`false`.  This file gives the first failed condition, with the
offending pid or channel where one exists, and proves that the reason
is `none` exactly when the existing check passes.  The checks
themselves are unchanged; this is a strengthening of what is
reported, not of what is accepted, and nothing is wired to an entry.

Conditions are tried in a fixed order (the order of `checkBoot`,
then `checkRestore`, then the boot match, then provenance), so the
reason for a given state is deterministic.

* `restoreReject_eq_none_iff`: `restoreReject st = none ↔ checkRestore st = true`;
* `restoreRejectBoot_eq_none_iff`, `restoreRejectFrom_eq_none_iff`:
  the same for the boot-matched and provenance checks;
* `restoreRejectFrom_genuine` (and the `restoreReject` /
  `restoreRejectBoot` versions): whatever reason is reported really
  holds of the state (`Genuine`), including the pid or channel it
  names;
* `restoreCheck_eq_checkRestoreBoot`: lane 2's entry check
  (`src/AxiomVM/Restore.lean`) is the proofs-side `checkRestoreBoot`
  by `rfl`, closing the duplication note in `spec/KERNEL.md` item 27,
  so `restoreState_eq_none_iff` gives the reason behind every refusal
  of the entry.
-/

namespace AxiomVM.Kernel.RestoreReason

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.ResumeProvenance

/-- The first failed restore condition. -/
inductive RestoreReject where
  /-- two ready processes share a pid -/
  | readyPidDup
  /-- two mailbox entries share a channel -/
  | channelDup
  /-- this ready process's stack is longer than its bound -/
  | stackOver (pid : Nat)
  /-- this channel's queue is longer than the capacity -/
  | queueOver (chan : Nat)
  /-- this ready process also has a finished or trapped record -/
  | readyRecorded (pid : Nat)
  /-- this ready process holds more capabilities than allowed -/
  | capsOver (pid : Nat)
  /-- two finished/trapped records share a pid -/
  | recordDup
  /-- this channel holds a value with no wire encoding -/
  | unpackable (chan : Nat)
  /-- more mailbox entries than `maxChannels` -/
  | tooManyChannels
  /-- capacity differs from the boot configuration -/
  | capacityMismatch (got boot : Nat)
  /-- `maxChannels` differs from the boot configuration -/
  | channelsMismatch (got boot : Nat)
  /-- this ready process is not a run of any audited start -/
  | notReachable (pid : Nat)
deriving DecidableEq, Repr

/-- `none` when `b` holds, the reason otherwise. -/
def need (b : Bool) (r : RestoreReject) : Option RestoreReject :=
  if b then none else some r

theorem need_eq_none {b : Bool} {r : RestoreReject} : need b r = none ↔ b = true := by
  cases b <;> simp [need]

/-- First failed condition of `checkRestore`. -/
def restoreReject (st : KernelState) : Option RestoreReject :=
  (need (decide (st.ready.map Process.pid).Nodup) .readyPidDup).or <|
  (need (decide (st.boxes.map Prod.fst).Nodup) .channelDup).or <|
  ((st.ready.find? (fun p => decide (p.maxStack < p.stack.length))).map
      (fun p => .stackOver p.pid)).or <|
  ((st.boxes.find? (fun e => decide (st.capacity < e.2.length))).map
      (fun e => .queueOver e.1)).or <|
  ((st.ready.find? (fun p => decide (p.pid ∈ st.finished.map Prod.fst
      ∨ p.pid ∈ st.trapped.map Prod.fst))).map (fun p => .readyRecorded p.pid)).or <|
  ((st.ready.find? (fun p => decide (st.maxCaps < p.caps.length))).map
      (fun p => .capsOver p.pid)).or <|
  (need (decide (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup) .recordDup).or <|
  ((st.boxes.find? (fun e => !(e.2.all (fun v => (packValue v).isSome)))).map
      (fun e => .unpackable e.1)).or <|
  need (decide (st.boxes.length ≤ st.maxChannels)) .tooManyChannels

theorem restoreReject_eq_none_iff (st : KernelState) :
    restoreReject st = none ↔ checkRestore st = true := by
  simp only [restoreReject, Option.or_eq_none_iff, need_eq_none, Option.map_eq_none_iff,
    List.find?_eq_none, checkRestore, restoreCheckBase, checkBoot, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', Bool.not_eq_false, Nat.not_lt, not_or]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩, h8⟩, h9⟩
  · rintro ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- First failed condition of `checkRestoreBoot`. -/
def restoreRejectBoot (bootCap bootCh : Nat) (st : KernelState) : Option RestoreReject :=
  (restoreReject st).or <|
  (need (decide (st.capacity = bootCap)) (.capacityMismatch st.capacity bootCap)).or <|
  need (decide (st.maxChannels = bootCh)) (.channelsMismatch st.maxChannels bootCh)

theorem restoreRejectBoot_eq_none_iff (bootCap bootCh : Nat) (st : KernelState) :
    restoreRejectBoot bootCap bootCh st = none ↔ checkRestoreBoot bootCap bootCh st = true := by
  simp only [restoreRejectBoot, Option.or_eq_none_iff, restoreReject_eq_none_iff, need_eq_none,
    checkRestoreBoot, restoreCheck, checkRestore, Bool.and_eq_true, and_assoc]

/-- First failed condition of `checkRestoreFrom`. -/
def restoreRejectFrom (bootCap bootCh : Nat) (st0 st : KernelState) : Option RestoreReject :=
  (restoreRejectBoot bootCap bootCh st).or <|
  (st.ready.find? (fun q => !(st0.ready.any (fun p => checkRunFrom p q)))).map
    (fun q => .notReachable q.pid)

theorem restoreRejectFrom_eq_none_iff (bootCap bootCh : Nat) (st0 st : KernelState) :
    restoreRejectFrom bootCap bootCh st0 st = none ↔
      checkRestoreFrom bootCap bootCh st0 st = true := by
  simp only [restoreRejectFrom, Option.or_eq_none_iff, restoreRejectBoot_eq_none_iff,
    Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true', Bool.not_eq_false,
    checkRestoreFrom, Bool.and_eq_true, List.all_eq_true]

/-! ## A reported reason really holds -/

/-- What each reason says about the state, relative to the boot
    numbers and the audited start. -/
def Genuine (bootCap bootCh : Nat) (st0 st : KernelState) : RestoreReject → Prop
  | .readyPidDup => ¬ (st.ready.map Process.pid).Nodup
  | .channelDup => ¬ (st.boxes.map Prod.fst).Nodup
  | .stackOver pid => ∃ p ∈ st.ready, p.pid = pid ∧ p.maxStack < p.stack.length
  | .queueOver chan => ∃ e ∈ st.boxes, e.1 = chan ∧ st.capacity < e.2.length
  | .readyRecorded pid => ∃ p ∈ st.ready, p.pid = pid ∧
      (p.pid ∈ st.finished.map Prod.fst ∨ p.pid ∈ st.trapped.map Prod.fst)
  | .capsOver pid => ∃ p ∈ st.ready, p.pid = pid ∧ st.maxCaps < p.caps.length
  | .recordDup => ¬ (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup
  | .unpackable chan => ∃ e ∈ st.boxes, e.1 = chan ∧ ∃ v ∈ e.2, packValue v = none
  | .tooManyChannels => st.maxChannels < st.boxes.length
  | .capacityMismatch got boot => got = st.capacity ∧ boot = bootCap ∧ got ≠ boot
  | .channelsMismatch got boot => got = st.maxChannels ∧ boot = bootCh ∧ got ≠ boot
  | .notReachable pid => ∃ q ∈ st.ready, q.pid = pid ∧ ∀ p ∈ st0.ready, ¬ RunFrom p q

theorem or_all {P : RestoreReject → Prop} {a b : Option RestoreReject}
    (ha : ∀ r, a = some r → P r) (hb : ∀ r, b = some r → P r) :
    ∀ r, a.or b = some r → P r := by
  intro r h
  cases a with
  | none => exact hb r (by simpa using h)
  | some x => exact ha r (by simpa using h)

theorem need_all {P : RestoreReject → Prop} {b : Bool} {r : RestoreReject}
    (h : b = false → P r) : ∀ x, need b r = some x → P x := by
  intro x hx
  cases b <;> simp [need] at hx
  exact hx ▸ h rfl

theorem find_all {α : Type} {P : RestoreReject → Prop} {l : List α} {f : α → Bool}
    {g : α → RestoreReject} (h : ∀ a ∈ l, f a = true → P (g a)) :
    ∀ x, (l.find? f).map g = some x → P x := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hx
  exact h a (List.mem_of_find?_eq_some ha) (List.find?_some ha)

theorem restoreReject_genuine (bootCap bootCh : Nat) (st0 st : KernelState) :
    ∀ r, restoreReject st = some r → Genuine bootCap bootCh st0 st r := by
  unfold restoreReject
  refine or_all (need_all (by simp [Genuine])) (or_all (need_all (by simp [Genuine]))
    (or_all (find_all ?_) (or_all (find_all ?_) (or_all (find_all ?_) (or_all (find_all ?_)
    (or_all (need_all (by simp [Genuine])) (or_all (find_all ?_)
    (need_all (by simp [Genuine])))))))))
  all_goals intro a ha hf
  all_goals first
    | exact ⟨a, ha, rfl, by simpa using hf⟩
    | (simp only [Bool.not_eq_true', List.all_eq_false, Option.isSome_iff_ne_none,
          ne_eq, Decidable.not_not] at hf
       exact ⟨a, ha, rfl, hf⟩)

theorem restoreRejectBoot_genuine (bootCap bootCh : Nat) (st0 st : KernelState) :
    ∀ r, restoreRejectBoot bootCap bootCh st = some r → Genuine bootCap bootCh st0 st r := by
  unfold restoreRejectBoot
  exact or_all (restoreReject_genuine bootCap bootCh st0 st)
    (or_all (need_all (by simp [Genuine])) (need_all (by simp [Genuine])))

theorem restoreRejectFrom_genuine (bootCap bootCh : Nat) (st0 st : KernelState) :
    ∀ r, restoreRejectFrom bootCap bootCh st0 st = some r → Genuine bootCap bootCh st0 st r := by
  unfold restoreRejectFrom
  refine or_all (restoreRejectBoot_genuine bootCap bootCh st0 st) (find_all ?_)
  intro q hq hf
  refine ⟨q, hq, rfl, fun p hp hr => ?_⟩
  have : checkRunFrom p q = true := (checkRunFrom_iff p q).mpr hr
  simp only [Bool.not_eq_true', List.any_eq_false] at hf
  exact absurd this (by simpa using hf p hp)

/-! ## Link to lane 2's restore entry -/

/-- Lane 2's entry check is the proofs-side boot-matched check. -/
theorem restoreCheck_eq_checkRestoreBoot (cfg : BootConfig) (st : KernelState) :
    restoreCheck cfg st = checkRestoreBoot cfg.capacity cfg.maxChannels st := rfl

theorem restoreCheck_iff_reason_none (cfg : BootConfig) (st : KernelState) :
    restoreCheck cfg st = true ↔ restoreRejectBoot cfg.capacity cfg.maxChannels st = none := by
  rw [restoreCheck_eq_checkRestoreBoot, restoreRejectBoot_eq_none_iff]

/-- The entry refuses exactly when a reason exists, and that reason
    really holds of the candidate. -/
theorem restoreState_eq_none_iff (cfg : BootConfig) (st : KernelState) :
    restoreState cfg st = none ↔
      ∃ r, restoreRejectBoot cfg.capacity cfg.maxChannels st = some r := by
  constructor
  · intro h
    cases hr : restoreRejectBoot cfg.capacity cfg.maxChannels st with
    | some r => exact ⟨r, rfl⟩
    | none =>
        have hc := (restoreCheck_iff_reason_none cfg st).mpr hr
        simp [restoreState, hc] at h
  · rintro ⟨r, hr⟩
    apply restoreState_none
    cases hc : restoreCheck cfg st with
    | false => rfl
    | true => simp [(restoreCheck_iff_reason_none cfg st).mp hc] at hr

end AxiomVM.Kernel.RestoreReason
