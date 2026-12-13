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

namespace CheckpointReplay.Once
open AxiomLang AxiomVM AxiomVM.Kernel

local instance : DecidableEq KernelState := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (KernelState.mk.injEq ..).symm.to_iff

-- One trusted session. The receiver initializes current from replay.
-- A receipt (including zero) retires this generation.
structure Cell where
  auth : Anchor
  gen : Nat
  current : Image
  receipt : Option Nat

structure Request where
  gen : Nat
  image : Image
  q : Nat
  n : Nat

def left (s : Cell) := s.auth.budget - s.current.2

def retire (s : Cell) (y : Image) : Cell :=
  { s with current := (y.1, s.current.2 + y.2), receipt := some y.2 }

def attempt (s : Cell) (r : Request) : Cell × Option Nat :=
  if r.gen = s.gen ∧ s.receipt = none ∧ r.image = s.current then
    match resume s.auth r.image r.q r.n with
    | some y => (retire s y, some y.2)
    | none => (s, none)
  else (s, none)

-- Receiver only. Keep source, quantum and total budget. Fail closed
-- unless the committed output is itself an exact live prefix.
def renew (s : Cell) (ticks : Nat) : Cell :=
  let a := { s.auth with ticks := ticks }
  if s.receipt.getD 0 > 0 ∧ replay a = some s.current ∧ s.current.1.ready ≠ [] then
    { s with auth := a, gen := s.gen + 1, receipt := none }
  else s

theorem rejected (s r) (h : (attempt s r).2 = none) :
    (attempt s r).1 = s ∧ left (attempt s r).1 = left s := by
  unfold attempt at *
  split <;> simp_all
  split <;> simp_all

theorem accepted {s r t u} (h : attempt s r = (t, some u)) :
    r.gen = s.gen ∧ s.receipt = none ∧ r.image = s.current ∧
    Valid s.auth r.image ∧ t.gen = s.gen ∧ t.receipt = some u ∧
    t.current.2 = s.current.2 + u ∧ t.current.2 ≤ s.auth.budget ∧
    left s = left t + u ∧
    commit s.current s.auth r.image r.q r.n = (t.current, u) := by
  unfold attempt at h
  split at h
  · rename_i g
    cases e : resume s.auth r.image r.q r.n with
    | none => simp [e] at h
    | some y =>
      simp only [e, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      have b := (accounting e).2.2
      rw [g.2.2] at b
      refine ⟨g.1,g.2.1,g.2.2,((exactStep ..).mp e).1,rfl,rfl,rfl,b,?_,?_⟩
      · simp only [left, retire]
        omega
      · unfold commit
        rw [e]
        simp only [retire,g.2.2]
  · simp at h

theorem complete (s r) (g : r.gen = s.gen) (a : s.receipt = none)
    (i : r.image = s.current) (v : Valid s.auth r.image) :
    (attempt s r).2.isSome = true := by
  simp only [attempt, ite_eq_left (show r.gen = s.gen ∧ s.receipt = none ∧
    r.image = s.current from ⟨g,a,i⟩), regular _ _ _ _ v.1 v.2]
  rfl

theorem renewed (s n) (h : renew s n ≠ s) :
    (renew s n).gen = s.gen + 1 ∧ (renew s n).receipt = none ∧
    (renew s n).current = s.current ∧ left (renew s n) = left s ∧
    Valid (renew s n).auth s.current ∧ s.receipt.getD 0 > 0 := by
  simp only [renew] at *
  split <;> simp_all [Valid,left]

-- All finite serial histories, including rejected attempts and renewals.
inductive Path : Cell → Cell → Prop where
  | nil (s) : Path s s
  | ask {s t} (p : Path s t) (r) : Path s (attempt t r).1
  | issue {s t} (p : Path s t) (n) : Path s (renew t n)

-- Starting just after a success, either still sealed, or strictly
-- later in BOTH generation and cumulative guest expenditure.
def Later (s t : Cell) : Prop :=
  t = s ∨ (s.gen < t.gen ∧ s.current.2 - s.receipt.getD 0 < t.current.2)

theorem later {s t} (p : Path s t) (a : s.receipt ≠ none) (b : s.receipt.getD 0 ≤ s.current.2) : Later s t := by
  induction p with
  | nil => exact Or.inl rfl
  | @ask z p r ih =>
    cases e : (attempt z r).2 with
    | none => rwa [(rejected z r e).1]
    | some u =>
      obtain ⟨_,openSlot,_,_,gen,_,cost,_⟩ := accepted
        (show attempt z r = ((attempt z r).1, some u) by rw [← e])
      rcases ih with rfl | ⟨i,j⟩
      · contradiction
      · exact Or.inr ⟨gen.symm ▸ i, by omega⟩
  | @issue z p n ih =>
    by_cases e : renew z n = z
    · rwa [e]
    obtain ⟨g,_,c,_,_,pos⟩ := renewed z n e
    right
    rw [g,c]
    rcases ih with rfl | ⟨i,j⟩
    · exact ⟨by omega,by omega⟩
    · exact ⟨by omega,j⟩

theorem once {s r t u z} (h : attempt s r = (t, some u)) (p : Path t z)
    (w : Request) (old : w.gen = r.gen ∨ w.image.2 ≤ r.image.2) :
    attempt z w = (z, none) := by
  obtain ⟨g,_,i,_,gen,receipt,cost,_⟩ := accepted h
  have l := later p (by simp [receipt]) (by simp [receipt,cost])
  have bad : ¬ (w.gen = z.gen ∧ z.receipt = none ∧ w.image = z.current) := by
    rintro ⟨e,f,k⟩
    rcases l with rfl | ⟨x,y⟩
    · simp_all
    · rw [receipt,cost] at y
      simp only [Option.getD_some, Nat.add_sub_cancel] at y
      rw [i,k] at old
      omega
  exact ite_eq_right bad

theorem pathBudget {s t} (p : Path s t) :
    t.auth.budget = s.auth.budget ∧ left t ≤ left s := by
  induction p with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | @ask z p r ih =>
    cases e : (attempt z r).2 with
    | none => rwa [(rejected z r e).1]
    | some u =>
      have h := accepted (show attempt z r = ((attempt z r).1, some u) by rw [← e])
      obtain ⟨_,_,_,_,_,_,_,_,balance,_⟩ := h
      refine ⟨?_, by omega⟩
      unfold attempt
      split
      · split <;> exact ih.1
      · exact ih.1
  | @issue z p n ih =>
    by_cases e : renew z n = z
    · rwa [e]
    refine ⟨?_, by rw [(renewed z n e).2.2.2.1]; exact ih.2⟩
    simp only [renew]
    split <;> exact ih.1

theorem noRenewZero (s n) (e : s.receipt = some 0) : renew s n = s := by
  simp [renew,e]

theorem refusedInvalid (s r) (v : ¬ Valid s.auth r.image) :
    attempt s r = (s,none) := by
  unfold attempt
  split
  · rw [(refuse s.current _ _ r.q r.n v).1]
  · rfl

def saved : Image := (mid 4,1)
def initial : Cell := ⟨anchor, 7, saved, none⟩
def finish : Request := ⟨7,saved,2,1⟩
def single : Request := { finish with q := 1 }
def idle : Request := { finish with n := 0 }
def forged : Request := { finish with image := (mid 5,1) }

-- Reusing the caller's anchor even with the latest output as old.
def unchecked (old : Image) := commit old anchor saved 2 1
theorem twice :
    (unchecked saved).1.1.finished = [(1,[.int 3])] ∧
    unchecked (unchecked saved).1 = unchecked saved ∧
    (unchecked saved).2 + (unchecked (unchecked saved).1).2 = 4 ∧
    (unchecked saved).1.2 = 3 ∧ left initial = 2 := by decide

-- An unchanged image and a zero delta cannot distinguish success from refusal.
def paused := (attempt initial idle).1
theorem zeroAndRetry :
    resume anchor saved 2 0 = some (saved.1,0) ∧
    commit saved anchor saved 2 0 = commit saved anchor forged.image 2 1 ∧
    (attempt initial idle).2 = some 0 ∧ paused.current = saved ∧
    (attempt paused finish).2 = none ∧
    resume anchor forged.image 2 1 = none ∧
    (attempt initial forged).2 = none ∧
    (attempt {initial with current := forged.image} forged).2 = none ∧
    (attempt (attempt initial forged).1 finish).2 = some 2 ∧
    (attempt initial { finish with gen := 6 }).2 = none ∧
    (attempt { initial with auth := {anchor with budget := 1} } finish).2 = some 0 := by
  repeat' first | apply And.intro | decide

-- Both workers read the same snapshot. Publishing both receipts would
-- overspend, while a last-writer-wins store still looks within budget.
def pair (x y : Cell) := ((attempt x single).2, (attempt y finish).2)
def partialCell := (attempt initial single).1
theorem race :
    pair initial initial = (some 1,some 2) ∧
    1 + 2 > left initial ∧ partialCell.gen = initial.gen ∧
    pair initial partialCell = (some 1,none) ∧
    (attempt (attempt initial finish).1 single).2 = none ∧
    left (attempt initial finish).1 = 0 := by decide

def next := renew partialCell 2
theorem rollover :
    replay short = replay anchor ∧
    (resume short saved 2 1).isSome ∧
    (attempt {initial with auth := short, gen := 8} {finish with gen := 8}).2 = some 1 ∧
    (renew partialCell 1).gen = 7 ∧ next.gen = 8 ∧ left next = 1 ∧
    (attempt next finish).2 = none ∧
    (attempt next {finish with gen := 8}).2 = none ∧
    (attempt next {finish with image := next.current}).2 = none ∧
    (attempt next ⟨8,next.current,1,1⟩).2 = some 1 ∧
    (attempt next ⟨8,next.current,1,1⟩).1.current = (tick 3 start,3) := by
  repeat' first | apply And.intro | decide

#print axioms rejected
#print axioms accepted
#print axioms complete
#print axioms renewed
#print axioms later
#print axioms once
#print axioms pathBudget
#print axioms noRenewZero
#print axioms refusedInvalid
#print axioms twice
#print axioms zeroAndRetry
#print axioms race
#print axioms rollover
end CheckpointReplay.Once
