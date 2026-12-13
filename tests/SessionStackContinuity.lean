import AxiomVM.SessionEntry

namespace SessionStackContinuity
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Completeness of the concrete scan on states carrying the restore invariant. -/
theorem rescan {st : KernelState} (h : Restored bootCfg st) :
    restoreCheck bootCfg st = true := by
  obtain ⟨⟨hr,hb,hs,hq⟩,hd,hc⟩ := h.boot
  have check : checkBoot st = true := by
    apply decide_eq_true
    refine ⟨hr,hb,hs,?_,hd,hc⟩
    rintro ⟨c,q⟩ he
    exact queueOf_eq_of_mem hb he ▸ hq c
  have wire : st.boxes.all (fun e => e.2.all (fun v => (packValue v).isSome)) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨c,q⟩ he
    apply List.all_eq_true.mpr
    intro v hv
    apply h.wire c v
    rwa [queueOf_eq_of_mem hb he]
  simp [restoreCheck, restoreCheckBase, check, wire, h.history, h.channels, h.capacity, h.maxChannels]

theorem admitted {st : KernelState} {s : BootSession} (h : bootSession st = some s) :
    s.rs.st = st := by
  unfold bootSession at h
  split at h
  · cases h
    rfl
  contradiction

/-- Finished and trapped records no longer have a Process.maxStack field. -/
def Fixed (st : KernelState) : Prop :=
  st.maxStackLimit = 9 ∧ totalProcesses st = 1 ∧
  ∀ p ∈ st.ready, p.pid = 1 ∧ p.maxStack = 9

theorem initial {raw : Raw} {s : BootSession} (h : sessionBootRaw raw = some s) :
    Fixed s.rs.st := by
  unfold sessionBootRaw sessionBootRawAt at h
  obtain ⟨e,_,he⟩ := bind_some_elim h
  obtain ⟨c,_,hc⟩ := bind_some_elim he
  rw [admitted hc]
  simp [Fixed, artifactState, totalProcesses]

theorem fixedTick {st : KernelState} (h : Fixed st) (q : Nat) :
    Fixed (tick q st) := by
  refine ⟨(tick_spawnBounds q st).2.2.2.1.trans h.1,
    (tick_count_preserved q st).trans h.2.1, ?_⟩
  have all := h.2.2
  unfold tick
  split
  · exact all
  rename_i p ps eq
  rw [eq] at all
  simp only [List.forall_mem_cons] at all
  split
  · exact all.2
  · exact all.2
  simpa only [List.forall_mem_append, List.forall_mem_singleton] using
    And.intro all.2 all.1

theorem fixedRun (q n b : Nat) {st : KernelState} (h : Fixed st) :
    Fixed (runBudget q n b st).1 := by
  induction n generalizing b st with
  | zero => exact h
  | succ n ih =>
    cases b with
    | zero => exact h
    | succ b => exact ih _ (fixedTick h (min q (b+1)))

structure Slice where
  quantum : Nat
  ticks : Nat
  budget : Nat

def run (s : BootSession) (r : Slice) :=
  runBootSession r.quantum r.ticks r.budget s

/-- Re-enter with precisely the output. The witness also passes bootSession. -/
def nextSession (s : BootSession) (r : Slice) : BootSession :=
  ⟨⟨bootCfg, (run s r).1, runBootSession_restored⟩, rfl⟩

theorem checked (s : BootSession) (r : Slice) :
    bootSession (run s r).1 = some (nextSession s r) := by
  have h : restoreCheck bootCfg (run s r).1 = true := rescan runBootSession_restored
  rw [bootSession, dite_eq_left h]
  rfl

theorem finite {raw : Raw} {s : BootSession} (h : sessionBootRaw raw = some s)
    (rs : List Slice) : Fixed (rs.foldl nextSession s).rs.st := by
  have hs := initial h
  clear h
  induction rs generalizing s with
  | nil => exact hs
  | cons r rs ih => exact ih (s := nextSession s r) (fixedRun _ _ _ hs)

/-- Run the actual admission scan at each boundary, including the last. -/
theorem replay {raw : Raw} {s : BootSession} (h : sessionBootRaw raw = some s)
    (rs : List Slice) :
    ∃ t : BootSession,
      rs.foldlM (fun a r => bootSession (run a r).1) s = some t ∧
      Fixed t.rs.st ∧ ∀ p ∈ t.rs.st.ready, p.stack.length ≤ 9 := by
  have hf := finite h rs
  refine ⟨rs.foldl nextSession s, ?_, hf, ?_⟩
  · clear hf h
    induction rs generalizing s with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldlM_cons, checked]
      apply ih
  · intro p hp
    have bound := (rs.foldl nextSession s).rs.checked.boot.1.2.2.1 p hp
    exact Nat.le_trans bound (Nat.le_of_eq (hf.2.2 p hp).2)

/-- An optional caller policy. Each requested budget is capped by the balance.
    The state path is still an ordinary sequence of product runs. -/
def shared (s : BootSession) (fuel : Nat) : List Slice → List Slice × Nat × Nat
  | [] => ([],0,fuel)
  | r :: rs =>
    let a := { r with budget := min r.budget fuel }
    let u := (run s a).2
    let tail := shared (nextSession s a) (fuel-u) rs
    (a :: tail.1, u + tail.2.1, tail.2.2)

def spent (s : BootSession) : List Slice → Nat
  | [] => 0
  | r :: rs => (run s r).2 + spent (nextSession s r) rs

theorem accounting (s : BootSession) (fuel : Nat) (rs : List Slice) :
    let t := shared s fuel rs
    spent s t.1 = t.2.1 ∧ t.2.1 + t.2.2 = fuel := by
  induction rs generalizing s fuel with
  | nil => simp [shared, spent]
  | cons r rs ih =>
    let a := { r with budget := min r.budget fuel }
    have le : (run s a).2 ≤ fuel :=
      Nat.le_trans (runBudget_spent_le_budget a.quantum a.ticks a.budget s.rs.st)
        (Nat.min_le_right _ _)
    obtain ⟨he,hs⟩ := ih (nextSession s a) (fuel - (run s a).2)
    simp only [shared, spent]
    exact ⟨congrArg ((run s a).2 + ·) he, by
      rw [Nat.add_assoc, hs, Nat.add_sub_of_le le]⟩

/-- One push before suspension, then a second push and subtraction. -/
private def sample : Raw := .sub (.litInt 2) (.litInt 1)

set_option maxRecDepth 4096 in
theorem suspended :
    (sessionRunRaw 1 1 1 sample).map (fun (st,u) => (st.ready,st.maxStackLimit,u)) =
      some ([⟨1,[.pushInt 1,.sub],[],[.int 2],[],9⟩],9,1) := rfl

private def experiment (m lim : Nat) :
    Option (Nat × Nat × Nat × List (Nat × List Value) × List (Nat × Trap)) := do
  let (st,u) ← sessionRunRaw 1 1 1 sample
  let [p] := st.ready | none
  let s ← bootSession { st with ready := [{ p with maxStack := m }], maxStackLimit := lim }
  let (t,v) := runBootSession 2 1 2 s
  return (u,v,t.maxStackLimit,t.finished,t.trapped)

set_option maxRecDepth 4096 in
theorem boundary :
    experiment 9 9 = some (1,2,9,[(1,[.int 1])],[]) ∧
    experiment 10 9 = some (1,2,9,[(1,[.int 1])],[]) ∧
    experiment 9 10 = some (1,2,10,[(1,[.int 1])],[]) ∧
    experiment 9 0 = some (1,2,0,[(1,[.int 1])],[]) ∧
    experiment 0 9 = none ∧
    experiment 1 9 = some (1,1,9,[],[(1,.stackOverflow)]) ∧
    experiment 2 9 = some (1,2,9,[(1,[.int 1])],[]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def compareFuel : Option (Nat × Nat × Nat × Nat) := do
  let s ← sessionBootRaw sample
  let rs : List Slice := [⟨1,1,1⟩,⟨1,1,1⟩]
  let t := shared s 1 rs
  return (spent s rs, spent s t.1, t.2.2, (rs.foldl nextSession s).rs.st.maxStackLimit)

set_option maxRecDepth 4096 in
theorem freshBudgets : compareFuel = some (2,1,0,9) := by decide

#print axioms rescan
#print axioms checked
#print axioms finite
#print axioms replay
#print axioms accounting
#print axioms suspended
#print axioms boundary
#print axioms freshBudgets
end SessionStackContinuity
