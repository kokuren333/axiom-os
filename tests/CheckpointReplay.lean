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

namespace CheckpointReplay.Once.FinalRight
open AxiomLang AxiomVM AxiomVM.Kernel

local instance : DecidableEq KernelState := by
  intro x y
  cases x
  cases y
  exact decidable_of_iff _ (KernelState.mk.injEq ..).symm.to_iff

-- No attempt or receiver renewal can ever escape a zero receipt.
theorem stuck {s t : Cell} (p : Path s t) (h : s.receipt = some 0) : t = s := by
  induction p with
  | nil => rfl
  | ask _ r ih => rw [ih]; simp [attempt,h]
  | issue _ n ih => rw [ih,noRenewZero s n h]

-- A positive receipt is useful only if a new live prefix can be certified.
theorem issueIff (s : Cell) (n : Nat) :
    renew s n ≠ s ↔ 0 < s.receipt.getD 0 ∧ Valid {s.auth with ticks := n} s.current := by
  constructor
  · intro h
    simp only [renew] at h
    split at h
    · assumption
    · contradiction
  · intro h e
    have a := congrArg Cell.gen e
    simp [renew,h.1,h.2.1,h.2.2] at a

theorem blocked {s t : Cell} (p : Path s t) (h : s.receipt ≠ none)
    (bad : ∀ n, ¬ Valid {s.auth with ticks := n} s.current) : t = s := by
  induction p with
  | nil => rfl
  | ask _ r ih => rw [ih]; simp [attempt,h]
  | issue _ n ih =>
    rw [ih]
    exact Classical.byContradiction fun e => bad n ((issueIff s n).mp e).2

-- Trusted remaining length l, one final right, no partial positive debit.
-- Idle acceptance is restricted to zero ticks. Replacement is atomic.
inductive Mode where
  | burn | rotate | progress
  deriving DecidableEq

structure Out where
  cell : Cell
  receipt : Option Nat
  wins : Nat

def send (m : Mode) (l : Nat) (s : Cell) (r : Request) : Out :=
  let deny : Out := ⟨s,none,0⟩
  if l ≤ r.n*r.q ∧ l ≤ left s then
    match attempt s r with
    | (t,some u) => ⟨t,some u,1⟩
    | _ => deny
  else if r.n = 0 ∧ m ≠ .progress then
    match attempt s r with
    | (t,some 0) =>
      ⟨if m = Mode.rotate then {s with gen := s.gen+1} else t,some 0,0⟩
    | _ => deny
  else deny

def trace (m : Mode) (l : Nat) (s : Cell) : List Request → Cell × Nat × Nat
  | [] => (s,0,0)
  | r::rs =>
    let o := send m l s r
    let (t,d,w) := trace m l o.cell rs
    (t,o.receipt.getD 0+d,o.wins+w)

-- Instantiated by TickBridge.exactWindow for a normal singleton.
def Window (s : Cell) (goal : KernelState) (l : Nat) :=
  ∀ q n, runBudget q n (left s) s.current.1 = (goal,l) ↔
    l ≤ left s ∧ l ≤ n*q

def OpenRight (s : Cell) (goal : KernelState) (l : Nat) :=
  s.receipt = none ∧ Valid s.auth s.current ∧ 0 < l ∧ l ≤ left s ∧ Window s goal l

def ticket (s : Cell) (l : Nat) : Request := ⟨s.gen,s.current,l,1⟩

theorem finalStep {s goal l} (h : OpenRight s goal l) (m : Mode) (r : Request)
    (g : r.gen = s.gen) (i : r.image = s.current) (cap : l ≤ r.n*r.q) :
    send m l s r = ⟨retire s (goal,l),some l,1⟩ := by
  obtain ⟨a,v,_,f,w⟩ := h
  have e := regular _ _ r.q r.n v.1 v.2
  change _ = some (runBudget r.q r.n (left s) s.current.1) at e
  rw [show runBudget r.q r.n _ _ = (goal,l) from (w _ _).mpr ⟨f,cap⟩] at e
  simp [send,cap,f,attempt,g,a,i,e]

theorem sealed (m l s rs) (h : s.receipt ≠ none) : trace m l s rs = (s,0,0) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have e : send m l s r = ⟨s,none,0⟩ := by simp [send,attempt,h]
    simp [trace,e,ih]

-- Exact alternatives, including the full retained authorization on retry.
theorem historyResult {s goal l} (h : OpenRight s goal l) (m : Mode) (safe : m ≠ .burn)
    (rs : List Request) :
    ∃ g, s.gen ≤ g ∧
      (trace m l s rs = ({s with gen := g},0,0) ∨
       trace m l s rs = (retire {s with gen := g} (goal,l),l,1)) := by
  induction rs generalizing s with
  | nil => exact ⟨_,Nat.le_refl _,Or.inl rfl⟩
  | cons r rs ih =>
    by_cases good : r.gen = s.gen ∧ r.image = s.current
    · by_cases cap : l ≤ r.n*r.q
      · refine ⟨_,Nat.le_refl _,Or.inr ?_⟩
        rw [trace,finalStep h m r good.1 good.2 cap,sealed _ _ _ _ (by simp [retire])]
        simp
      · by_cases z : r.n = 0 ∧ m ≠ .progress
        · have rot : m = Mode.rotate := by cases m <;> simp_all
          have e : send m l s r = ⟨{s with gen := s.gen+1},some 0,0⟩ := by
            simp [send,z.1,rot,attempt,good.1,good.2,h.1,regular _ _ _ 0 h.2.1.1 h.2.1.2,
              runBudget,Nat.ne_of_gt h.2.2.1]
          obtain ⟨g,b,u⟩ := ih (s := {s with gen := s.gen+1}) h
          refine ⟨g,Nat.le_trans (Nat.le_succ _) b,?_⟩
          rcases u with u|u <;> simp [trace,e,u]
        · have e : send m l s r = ⟨s,none,0⟩ := by simp [send,cap,z]
          have eq : trace m l s (r::rs) = trace m l s rs := by simp [trace,e]
          rw [eq]; exact ih h
    · have a : attempt s r = (s,none) := by simp [attempt,h.1,good]
      have e : send m l s r = ⟨s,none,0⟩ := by simp [send,a]
      have eq : trace m l s (r::rs) = trace m l s rs := by simp [trace,e]
      rw [eq]; exact ih h

theorem ledger {s goal l} (h : OpenRight s goal l) (m : Mode) (safe : m ≠ .burn)
    (rs : List Request) :
    let (t,d,w) := trace m l s rs
    left t + d = left s ∧ w ≤ 1 ∧ d = w*l ∧
    (w = 0 → send m l t (ticket t l) = ⟨retire t (goal,l),some l,1⟩) ∧
    (w = 1 → t.current.1 = goal ∧ t.receipt = some l) := by
  obtain ⟨g,_,e|e⟩ := historyResult h m safe rs
  · rw [e]
    exact ⟨rfl,by decide,by simp,fun _ => finalStep
      (s := {s with gen := g}) h m _ rfl rfl (by simp [ticket]),by simp⟩
  · rw [e]
    have b := h.2.2.2.1
    simp [retire,left] at b ⊢
    omega

-- Stuttering schedules exist at every length, even with fresh requests.
def zeros (m : Mode) (s : Cell) : Nat → List Request
  | 0 => []
  | n+1 => ⟨s.gen,s.current,1,0⟩ ::
      zeros m {s with gen := if m = Mode.rotate then s.gen+1 else s.gen} n

theorem starvation {s goal l} (h : OpenRight s goal l) (m : Mode) (safe : m ≠ .burn)
    (n : Nat) : (zeros m s n).length = n ∧
    trace m l s (zeros m s n) =
      ({s with gen := if m = Mode.rotate then s.gen+n else s.gen},0,0) := by
  induction n generalizing s with
  | zero => simp [zeros,trace]
  | succ n ih =>
    let t := {s with gen := if m = Mode.rotate then s.gen+1 else s.gen}
    obtain ⟨a,b⟩ := ih (s := t) h
    have e : send m l s ⟨s.gen,s.current,1,0⟩ =
        ⟨t,if m = Mode.rotate then some 0 else none,0⟩ := by
      cases m <;> first | contradiction | simp [send,t,attempt,h.1,regular _ _ 1 0 h.2.1.1 h.2.1.2,
        runBudget,Nat.ne_of_gt h.2.2.1] <;> exact (congrArg (fun a => {s with receipt := a}) h.1)
    rw [zeros, List.length_cons, a, trace,e]; dsimp only; rw [b]
    cases m <;> simp [t,Nat.add_right_comm] <;> omega

-- External fee pool: a retry may use exactly the slack.
theorem slack (f d l : Nat) (positive : 0 < l) : l ≤ f-d ↔ d+l ≤ f := by omega

def lit : Cell := ⟨⟨.litInt 7,1,0,1⟩,3,(artifactState [.pushInt 7],0),none⟩
def waitReq : Request := ⟨3,lit.current,1,0⟩
def frozen := (attempt lit waitReq).1
def fresh := (send .rotate 1 lit waitReq).cell

theorem minimum :
    (attempt lit waitReq).2 = some 0 ∧ frozen.receipt = some 0 ∧
    left frozen = 1 ∧ frozen.current = lit.current ∧
    (attempt frozen (ticket frozen 1)).2 = none ∧
    (send .burn 1 lit waitReq).cell = frozen ∧
    fresh.gen = 4 ∧ (attempt fresh (ticket lit 1)).2 = none ∧
    (attempt fresh (ticket fresh 1)).1.current.1.finished = [(1,[.int 7])] ∧
    (send .progress 1 lit waitReq).receipt = none ∧
    (trace .progress 1 lit [waitReq,ticket lit 1,ticket lit 1]).2 = (1,1) ∧
    (trace .rotate 1 lit [waitReq,ticket lit 1,ticket fresh 1,ticket fresh 1]).2 = (1,1) ∧
    (send .rotate 1 lit {waitReq with gen := 2}).receipt = none ∧
    (send .rotate 1 lit {waitReq with image := saved}).receipt = none ∧
    (send .rotate 1 lit {waitReq with n := 1, q := 0}).receipt = none ∧
    (attempt lit {waitReq with n := 1, q := 0}).2 = some 0 ∧
    (send .rotate 2 initial forged).receipt = none ∧
    (send .progress 2 initial single).receipt = none ∧
    (attempt next (ticket next 1)).2 = some 1 ∧
    (attempt {lit with auth := {lit.auth with budget := 0}} (ticket lit 1)).2 = some 0 ∧
    (1:Nat)-1 < 1 := by
  repeat' first | apply And.intro | decide | rfl

-- A quantum-two anchor skips the one-instruction prefix forever.
def wide : Cell := ⟨{anchor with quantum := 2, ticks := 0},7,(start,0),none⟩
def splitCell := (attempt wide (ticket wide 1)).1

theorem skipped (n : Nat) : ¬ Valid {splitCell.auth with ticks := n} splitCell.current := by
  intro v
  have a := congrArg (fun y : Option Image => y.map Prod.snd) v.1
  cases n with
  | zero => exact absurd a (by decide)
  | succ n =>
    change some (2 + (runBudget 2 n 1 (tick 2 start)).2) = some 1 at a
    have e := Option.some.inj a
    omega

theorem stranded {t} (p : Path splitCell t) :
    t = splitCell ∧ splitCell.receipt = some 1 ∧ left splitCell = 2 ∧
      runBudget 2 1 2 splitCell.current.1 = (tick 3 start,2) :=
  ⟨blocked p (by decide) skipped,by decide,by decide,by decide⟩

-- On the original API a live credential must actually be reachable.
theorem reopen (s : Cell) (h : s.receipt ≠ none) :
    (∃ t, Path s t ∧ t.receipt = none) ↔
      0 < s.receipt.getD 0 ∧ ∃ n, Valid {s.auth with ticks := n} s.current := by
  constructor
  · rintro ⟨t,p,o⟩
    have ne : t ≠ s := fun e => h (e ▸ o)
    constructor
    · cases a : s.receipt with
      | none => contradiction
      | some u =>
        cases u with
        | zero => exact False.elim (ne (stuck p a))
        | succ => simp
    · exact Classical.byContradiction fun bad =>
        ne (blocked p h fun n v => bad ⟨n,v⟩)
  · rintro ⟨pos,n,v⟩
    exact ⟨_,Path.issue (.nil s) n,(renewed s n ((issueIff s n).mpr ⟨pos,v⟩)).2.1⟩

theorem denial (m l s r) (e : (send m l s r).receipt = none) :
    (send m l s r).cell = s ∧ (send m l s r).wins = 0 := by
  revert e
  unfold send
  dsimp only
  split <;> split <;> try split
  all_goals simp

#print axioms stuck
#print axioms issueIff
#print axioms blocked
#print axioms finalStep
#print axioms sealed
#print axioms historyResult
#print axioms ledger
#print axioms starvation
#print axioms slack
#print axioms minimum
#print axioms skipped
#print axioms stranded
#print axioms reopen
#print axioms denial
end CheckpointReplay.Once.FinalRight
