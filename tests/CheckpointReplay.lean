import AxiomVM.SessionEntry

/- Research model. One trusted, current prefix of a raw session, no IPC or
   retries. The caller owns the anchor and must retire it atomically on
   success. The saved pair is untrusted. Units are guest instructions. -/
namespace CheckpointReplay
open AxiomLang AxiomVM AxiomVM.Kernel

local instance : DecidableEq KernelState := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (KernelState.mk.injEq ..).symm.to_iff

structure Anchor where
  raw : Raw
  quantum : Nat
  ticks : Nat
  budget : Nat

abbrev Image := KernelState × Nat

def replay (a : Anchor) := sessionRunRaw a.quantum a.ticks a.budget a.raw

def Valid (a : Anchor) (i : Image) : Prop :=
  replay a = some i ∧ i.1.ready ≠ []

def resume (a : Anchor) (i : Image) (q n : Nat) : Option Image :=
  if replay a = some i ∧ i.1.ready ≠ [] then
    some (runBudget q n (a.budget - i.2) i.1)
  else none

theorem exactStep (a i q n y) :
    resume a i q n = some y ↔ Valid a i ∧
      runBudget q n (a.budget - i.2) i.1 = y := by
  unfold resume Valid
  split <;> simp_all

theorem regular (a i q n) (h : replay a = some i) (live : i.1.ready ≠ []) :
    resume a i q n = some (runBudget q n (a.budget - i.2) i.1) :=
  (exactStep ..).2 ⟨⟨h, live⟩, rfl⟩

/-- Failure keeps the receiver's own state, never the rejected image. -/
def commit (old : Image) (a : Anchor) (i : Image) (q n : Nat) : Image × Nat :=
  match resume a i q n with
  | none => (old, 0)
  | some y => ((y.1, i.2 + y.2), y.2)

theorem refuse (old a i q n) (h : ¬ Valid a i) :
    resume a i q n = none ∧ commit old a i q n = (old, 0) := by
  unfold Valid at h
  simp [commit, resume, h]

theorem fromBoot {a i} (h : Valid a i) :
    ∃ s, sessionBootRaw a.raw = some s ∧
      runBootSession a.quantum a.ticks a.budget s = i := by
  have e := h.1
  unfold replay sessionRunRaw at e
  cases hs : sessionBootRaw a.raw with
  | none => simp [hs] at e
  | some s => exact ⟨s, rfl, by simpa [hs] using e⟩

theorem accounting {a i q n y} (h : resume a i q n = some y) :
    Restored bootCfg i.1 ∧ Restored bootCfg y.1 ∧ i.2 + y.2 ≤ a.budget := by
  obtain ⟨v, rfl⟩ := (exactStep ..).1 h
  obtain ⟨s, _, rfl⟩ := fromBoot v
  have r := runBootSession_restored (s := s) (quantum := a.quantum)
    (ticks := a.ticks) (budget := a.budget)
  generalize he : runBootSession a.quantum a.ticks a.budget s = j at *
  have b := runBudget_spent_le_budget a.quantum a.ticks a.budget s.rs.st
  change (runBootSession a.quantum a.ticks a.budget s).2 ≤ a.budget at b
  rw [he] at b
  have d := runBudget_spent_le_budget q n (a.budget - j.2) j.1
  exact ⟨r, restored_runBudget q n _ r, by omega⟩

def Fixed (st : KernelState) : Prop :=
  st.maxStackLimit = 9 ∧ ∀ p ∈ st.ready, p.maxStack = 9

theorem tickFixed (q st) (h : Fixed st) : Fixed (tick q st) := by
  refine ⟨(tick_spawnBounds q st).2.2.2.1.trans h.1, ?_⟩
  have hp := h.2
  unfold tick
  split
  · exact hp
  · rename_i p ps e
    rw [e] at hp
    simp only [List.forall_mem_cons] at hp
    split
    · exact hp.2
    · exact hp.2
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hp.2 _ hx
      · exact hp.1

theorem fixed (q n b st) (h : Fixed st) : Fixed (runBudget q n b st).1 := by
  induction n generalizing b st with
  | zero => exact h
  | succ n ih =>
    cases b with
    | zero => exact h
    | succ b => exact ih _ _ (tickFixed (min q (b+1)) st h)

set_option maxRecDepth 8000
/-- With one process and no other operations, any live process still
    carries exactly the suffix indexed by cumulative guest expenditure. -/
def SuffixAt (c : List Instr) (k : Nat) (s : KernelState) : Prop :=
  s.ready = [] ∨ ∃ p, s.ready = [p] ∧
    ∃ pre, pre ++ p.code = c ∧ List.length pre = k

theorem advance (c k st q) (h : SuffixAt c k st) :
    SuffixAt c (k + tickUsed q st) (tick q st) := by
  rcases h with e | ⟨p,e,pre,rfl,rfl⟩
  · left
    simp [tick,e]
  · unfold tick tickUsed
    simp only [e]
    cases he : execPartial p.maxStack p.env q p.code p.stack with
    | done => exact Or.inl rfl
    | trapped => exact Or.inl rfl
    | suspended rest stack u =>
      obtain ⟨d,hd,hu⟩ := execPartial_suspended_suffix _ _ _ _ _ _ _ _ he
      right
      refine ⟨_, rfl, pre ++ d, ?_, ?_⟩
      · exact (List.append_assoc ..).trans (congrArg (pre ++ ·) hd)
      · simp [Partial.used,hu]

theorem suffixRun (c k st q n b) (h : SuffixAt c k st) :
    SuffixAt c (k + (runBudget q n b st).2) (runBudget q n b st).1 := by
  induction n generalizing k st b with
  | zero => exact h
  | succ n ih =>
    cases b with
    | zero => exact h
    | succ b =>
      simp only [runBudget, ← Nat.add_assoc]
      exact ih _ _ _ (advance _ _ _ _ h)

theorem history {a i q n y} (h : resume a i q n = some y) :
    ∃ c, runBudget a.quantum a.ticks a.budget (artifactState c) = i ∧
      Fixed i.1 ∧ Fixed y.1 ∧ SuffixAt c i.2 i.1 ∧ SuffixAt c (i.2+y.2) y.1 := by
  obtain ⟨v,rfl⟩ := (exactStep ..).1 h
  obtain ⟨s,hs,rfl⟩ := fromBoot v
  unfold sessionBootRaw sessionBootRawAt at hs
  cases he : checkClosedWeighted sessionCap .int a.raw with
  | none => simp [he] at hs
  | some e =>
    cases hc : compile e with
    | none => simp [he,hc] at hs
    | some c =>
      have hb : bootSession (artifactState c) = some s := by simpa [he,hc] using hs
      unfold bootSession at hb
      split at hb
      · cases hb
        have f : Fixed (artifactState c) := by simp [Fixed,artifactState]
        have z : SuffixAt c 0 (artifactState c) := Or.inr ⟨_,rfl,[],rfl,rfl⟩
        have w := fixed a.quantum a.ticks a.budget _ f
        have t := suffixRun c 0 _ a.quantum a.ticks a.budget z
        rw [Nat.zero_add] at t
        exact ⟨c,rfl,w,fixed _ _ _ _ w,t,suffixRun _ _ _ _ _ _ t⟩
      · contradiction

#print axioms history
set_option maxHeartbeats 2000000
def raw : Raw := .sub (.litInt 4) (.litInt 1)
def anchor : Anchor := ⟨raw, 1, 1, 3⟩
def start := artifactState [.pushInt 4, .pushInt 1, .sub]
def mid (x : Int) (op : Instr := .sub) : KernelState :=
  { start with ready := [{pid := 1, code := [.pushInt 1, op], stack := [.int x],
                          env := [], caps := [], maxStack := 9}] }

def observe (z : Option Image) :=
  z.map fun y => (y.1.finished, y.1.ready.length, y.2)

def plain (st : KernelState) (b : Nat) :=
  observe ((bootSession st).map (runBootSession 2 1 b))

theorem values :
    replay anchor = some (mid 4, 1) ∧
    plain (mid 4) 2 = some ([(1,[.int 3])],0,2) ∧
    plain (mid 5) 2 = some ([(1,[.int 4])],0,2) ∧
    observe (resume anchor (mid 4,1) 2 1) = some ([(1,[.int 3])],0,2) ∧
    resume anchor (mid 5,1) 2 1 = none ∧
    resume anchor (mid 4 .add,1) 2 1 = none := by repeat' first | constructor | decide

def short : Anchor := { anchor with budget := 2 }
theorem charges :
    replay short = some (mid 4,1) ∧
    observe (resume short (mid 4,1) 2 1) = some ([],1,1) ∧
    plain (mid 4) (2-0) = some ([(1,[.int 3])],0,2) ∧
    resume short (mid 4,0) 2 1 = none ∧
    resume short (mid 4,3) 2 1 = none ∧
    resume short (mid 5,0) 2 1 = none ∧
    resume short (start,0) 2 1 = none := by repeat' first | constructor | decide

theorem boundaries :
    resume {anchor with ticks := 3} (tick 3 start,3) 1 1 = none ∧
    replay {anchor with ticks := 3} = some (tick 3 start,3) ∧
    resume {anchor with budget := 1} (mid 4,1) 2 1 = some (mid 4,0) ∧
    resume {anchor with ticks := 0} (start,0) 1 1 = some (mid 4,1) ∧
    resume anchor ({mid 4 with maxStackLimit := 10},1) 2 1 = none ∧
    resume anchor ({mid 4 with ready := (mid 4).ready.map (fun p => {p with maxStack := 8})},1) 2 1 = none ∧
    commit (start,0) short (mid 5,0) 2 1 = ((start,0),0) ∧
    commit (start,0) anchor (mid 4,1) 2 1 = ((tick 3 start,3),2) := by
  repeat' first | constructor | decide

#print axioms exactStep
#print axioms boundaries
#print axioms regular
#print axioms refuse
#print axioms fromBoot
#print axioms accounting
#print axioms fixed
#print axioms values
#print axioms charges
end CheckpointReplay
