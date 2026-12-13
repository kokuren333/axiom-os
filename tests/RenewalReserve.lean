import AxiomVM.SessionEntry

/- Sequential comparison. One instruction per resume. A positive suspended
   receipt must be exchanged for a new generation in a separate request.
   No extra final ticket, no competing process, trusted internal images. -/
namespace RenewalReserve
open AxiomLang AxiomVM AxiomVM.Kernel

-- Each recursive call starts with a fresh matching right. Consume one
-- request on completion, two on suspension followed by renewal.
def drain (b : Nat) : List Instr → List Value → Nat → Nat → Option (List Value)
  | [], a, _, _ => some a
  | i::r, a, f, n =>
    if f = 0 ∨ n = 0 then none else
    match execPartial b [] 1 (i::r) a with
    | .done v 1 => some v
    | .suspended _ t 1 =>
      if n < 2 then none else drain b r t (f-1) (n-2)
    | _ => none

theorem exactDrain (b : Nat) (c : List Instr) (a v : List Value) (f n : Nat)
    (ok : execPartial b [] c.length c a = .done v c.length) :
    drain b c a f n = some v ↔ c.length ≤ f ∧ 2*c.length ≤ n+1 := by
  induction c generalizing a f n with
  | nil => simp [execPartial] at ok; simp [drain,ok]
  | cons i r ih =>
    simp only [List.length_cons,execPartial] at ok
    cases e : step b [] i a with
    | error => simp [e] at ok
    | ok t =>
      cases z : execPartial b [] r.length r t <;> simp [e,z] at ok
      obtain ⟨rfl,rfl⟩ := ok
      have recOK := ih t (f-1) (n-2) z
      cases r with
      | nil =>
        simp [execPartial] at z
        simp [drain,execPartial,e,z]
        omega
      | cons j r =>
        rw [drain]
        simp only [execPartial,e,List.length_cons] at recOK ⊢
        split
        · simp; omega
        split
        · simp; omega
        rw [recOK]
        omega

structure Cell where
  gen : Nat
  cap : Nat
  rest : List Instr
  stack : List Value
  right : Option Nat
  fuel : Nat
  asks : Nat
  deriving DecidableEq

def resume (s : Cell) (g : Nat) : Cell × String :=
  if s.right ≠ some g ∨ s.gen ≠ g ∨ s.asks = 0 ∨ s.fuel = 0 then (s,"deny")
  else
    let t := {s with right := none, fuel := s.fuel-1, asks := s.asks-1}
    match execPartial s.cap [] 1 s.rest s.stack with
    | .done v 1 => ({t with rest := [],stack := v},"commit")
    | .suspended r a 1 => ({t with rest := r,stack := a},"spent")
    | _ => (s,"invalid")

-- Only a positive suspension can leave a nonempty spent image here.
def renew (s : Cell) : Cell :=
  if s.right = none ∧ s.rest ≠ [] ∧ s.asks > 0 then
    {s with gen := s.gen+1,right := some (s.gen+1),asks := s.asks-1}
  else s

theorem consumed (s : Cell) (g : Nat) (h : s.right = none) :
    resume s g = (s,"deny") := by simp [resume,h]

theorem fresh (s : Cell) (h : renew s ≠ s) :
    (renew s).right = some (s.gen+1) ∧ resume (renew s) s.gen = (renew s,"deny") := by
  unfold renew at *
  split
  · simp [resume]
  · rename_i hn; simp [hn] at h

-- Proposal is a pure semantic preview, not a free production VM call.
def propose (s : Cell) (c : List Instr) (b q : Nat) : Cell × String × Nat :=
  match execPartial b [] q c [] with
  | .trapped _ u => (s,"trap",u)
  | .done v u => ({s with right := none,rest := [],stack := v},"commit",u)
  | .suspended r a u =>
    match execPartial b [] r.length r a with
    | .done .. =>
      ({s with gen := s.gen+1,cap := b,rest := r,stack := a,right := some (s.gen+1)},"held",u)
    | _ => (s,"unfit",u)

def retry (s : Cell) (c d : List Instr) (g b q : Nat) : Cell × String :=
  if s.right ≠ some s.gen ∨ g ≠ s.gen ∨ d ≠ c ∨ b > s.cap ∨ q > s.fuel ∨ s.asks = 0
    then (s,"deny")
  else
    let (t,w,u) := propose s c b q
    if u + t.rest.length > s.fuel ∨ 2*t.rest.length > s.asks then (s,"reserve")
    else ({t with fuel := s.fuel-u,asks := s.asks-1},w)

theorem funded (s t : Cell) (v : List Value) (u : Nat)
    (ok : execPartial t.cap [] t.rest.length t.rest t.stack = .done v t.rest.length)
    (paid : u ≤ s.fuel) (slot : 0 < s.asks) :
    drain t.cap t.rest t.stack (s.fuel-u) (s.asks-1) = some v ↔
      u+t.rest.length ≤ s.fuel ∧ 2*t.rest.length ≤ s.asks := by
  rw [exactDrain _ _ _ _ _ _ ok]
  omega

def code : List Instr := [.pushInt 1,.pushInt 0,.add]
def received : Option (List Instr × Nat) := do
  let bs ← sessionBootRaw (.add (.litInt 1) (.litInt 0))
  let [p] := bs.rs.st.ready | none
  guard (p.env = [] ∧ p.stack = [])
  return (p.code,p.maxStack)

def root (f n : Nat) : Cell := ⟨1,9,[.add],[.int 0,.int 1],some 1,f,n⟩
def test (f n b q : Nat) := retry (root f n) code code 1 b q
def kept := (test 3 4 2 1).1
def spent := (resume kept 2).1
def next := renew spent
def last := (resume next 3).1

theorem path :
    received = some (code,9) ∧
    execPartial 9 [] 3 code [] = .done [.int 1] 3 ∧
    execPartial 9 [] 2 code [] = .suspended [.add] [.int 0,.int 1] 2 ∧
    test 3 3 2 1 = (root 3 3,"reserve") ∧
    drain 2 [.pushInt 0,.add] [.int 1] 2 2 = none ∧
    test 3 4 2 1 = (⟨2,2,[.pushInt 0,.add],[.int 1],some 2,2,3⟩,"held") ∧
    resume kept 1 = (kept,"deny") ∧
    spent = ⟨2,2,[.add],[.int 0,.int 1],none,1,2⟩ ∧
    resume spent 2 = (spent,"deny") ∧
    next = ⟨3,2,[.add],[.int 0,.int 1],some 3,1,1⟩ ∧
    resume next 3 = (⟨3,2,[],[.int 1],none,0,0⟩,"commit") ∧
    renew last = last := by repeat' first | constructor | rfl

theorem boundaries :
    test 3 5 2 0 = (root 3 5,"reserve") ∧
    test 3 6 2 0 = (⟨2,2,code,[],some 2,3,5⟩,"held") ∧
    test 2 4 2 1 = (root 2 4,"reserve") ∧
    test 2 2 1 2 = (root 2 2,"reserve") ∧
    test 3 2 1 3 = (root 1 1,"trap") ∧
    test 2 2 1 1 = (root 1 1,"unfit") ∧
    test 1 2 1 0 = (root 1 1,"unfit") ∧
    test 3 1 2 3 = (⟨1,9,[],[.int 1],none,0,0⟩,"commit") ∧
    retry kept code code 2 3 0 = (kept,"deny") ∧
    retry kept code code 1 2 0 = (kept,"deny") ∧
    retry kept code [.pushInt 1] 2 2 0 = (kept,"deny") := by decide

#print axioms exactDrain
#print axioms funded
#print axioms consumed
#print axioms fresh
#print axioms path
#print axioms boundaries

theorem doneLength (b : Nat) (c : List Instr) (a v : List Value) (k : Nat)
    (h : execPartial b [] c.length c a = .done v k) : k = c.length := by
  induction c generalizing a k with
  | nil => simp [execPartial] at h; simp [h]
  | cons i r ih =>
    simp only [List.length_cons,execPartial] at h
    cases e : step b [] i a with
    | error => simp [e] at h
    | ok t =>
      cases z : execPartial b [] r.length r t <;> simp [e,z] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [ih _ _ z,List.length_cons]

theorem joinRun (b q : Nat) (c : List Instr) (s : List Value)
    (r : List Instr) (a v : List Value) (u : Nat)
    (h : execPartial b [] q c s = .suspended r a u)
    (z : execPartial b [] r.length r a = .done v r.length) :
    r ≠ [] ∧ execPartial b [] c.length c s = .done v c.length := by
  induction c generalizing q s u with
  | nil => simp [execPartial] at h
  | cons i c ih =>
    cases q with
    | zero =>
      simp [execPartial] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨by simp,z⟩
    | succ q =>
      cases e : step b [] i s with
      | error => simp [execPartial,e] at h
      | ok t =>
        cases w : execPartial b [] q c t <;> simp [execPartial,e,w] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨pos,run⟩ := ih _ _ _ w
        exact ⟨pos,by simp [execPartial,e,run]⟩

#print axioms joinRun
theorem heldPath (s : Cell) (c d : List Instr) (g b q : Nat) (t : Cell)
    (h : retry s c d g b q = (t,"held")) :
    d = c ∧ g = s.gen ∧ b ≤ s.cap ∧ t.cap = b ∧ t.gen = g+1 ∧
    t.right = some t.gen ∧ t.asks + 1 = s.asks ∧
    t.rest ≠ [] ∧ ∃ v, execPartial b [] c.length c [] = .done v c.length ∧
      drain t.cap t.rest t.stack t.fuel t.asks = some v := by
  unfold retry at h
  split at h
  · simp at h
  rename_i good
  simp at good
  unfold propose at h
  cases e : execPartial b [] q c [] with
  | done v u | trapped v u => simp [e] at h; split at h <;> simp at h
  | suspended r a u =>
    cases z : execPartial b [] r.length r a with
    | trapped x y | suspended x y _ => simp [e,z] at h; split at h <;> simp at h
    | done v k =>
      have eq : k = r.length := by
        exact doneLength b r a v k z
      subst k
      simp [e,z] at h
      split at h
      · simp at h
      rename_i paid
      simp at h
      subst t
      simp only
      refine ⟨good.2.2.1,good.2.1,good.2.2.2.1,True.intro,by omega,True.intro,by omega,(joinRun _ _ _ _ _ _ _ _ e z).1,v,(joinRun _ _ _ _ _ _ _ _ e z).2,?_⟩
      rw [exactDrain _ _ _ _ _ _ z]
      omega

#print axioms doneLength
#print axioms heldPath

-- A real path in the explicit single-use machine. No zero-work renewal.
inductive Finishes : Cell → List Value → Prop where
  | lastStep (s t : Cell) (h : resume s s.gen = (t,"commit"))
      (closed : t.right = none) : Finishes s t.stack
  | more (s t : Cell) (v : List Value) (h : resume s s.gen = (t,"spent"))
      (closed : t.right = none) (newGen : (renew t).gen = s.gen+1)
      (later : Finishes (renew t) v) : Finishes s v

theorem realize (s : Cell) (v : List Value) (live : s.right = some s.gen)
    (pos : s.rest ≠ []) (ok : drain s.cap s.rest s.stack s.fuel s.asks = some v) :
    Finishes s v := by
  obtain ⟨g,b,c,a,right,f,n⟩ := s
  dsimp only at *
  subst right
  induction c generalizing g a f n with
  | nil => contradiction
  | cons i r ih =>
    rw [drain] at ok
    split at ok
    · contradiction
    rename_i enough
    have fn : f ≠ 0 ∧ n ≠ 0 := by omega
    cases e : step b [] i a with
    | error => simp [execPartial,e] at ok
    | ok t =>
      cases r with
      | nil =>
        simp [execPartial,e] at ok
        subst v
        exact .lastStep _ ⟨g,b,[],t,none,f-1,n-1⟩
          (by simp [resume,fn,execPartial,e]) rfl
      | cons j r =>
        simp only [execPartial,e] at ok
        split at ok
        · contradiction
        rename_i two
        have avail : n-1 > 0 := by omega
        refine .more _ ⟨g,b,j::r,t,none,f-1,n-1⟩ _
          (by simp [resume,fn,execPartial,e]) rfl (by simp [renew,avail]) ?_
        simpa [renew,avail,Nat.sub_sub] using ih (g+1) t (f-1) (n-2) (by simp) ok

#print axioms realize

theorem authorizedFinish (s : Cell) (c d : List Instr) (g b q B : Nat) (t : Cell)
    (v : List Value) (cap : s.cap ≤ B)
    (auth : execPartial B [] c.length c [] = .done v c.length)
    (h : retry s c d g b q = (t,"held")) : Finishes t v := by
  obtain ⟨_,_,le,_,_,live,_,pos,w,run,path⟩ := heldPath _ _ _ _ _ _ _ h
  have a := execPartial_done_exec B [] _ _ _ _ _ auth
  have p := execPartial_done_exec b [] _ _ _ _ _ run
  have e := exec_maxStack_mono _ _ _ _ _ (Nat.le_trans le cap) (by simp) p
  rw [a] at e
  cases e
  exact realize t _ live pos path

#print axioms authorizedFinish

def firstHold := (test 6 8 2 1).1
def again (s : Cell) (g b q : Nat) := retry s code code g b q
def charged := (again firstHold 2 1 3).1
def rewindSlot := (again charged 2 2 0).1

theorem mixed :
    firstHold = ⟨2,2,[.pushInt 0,.add],[.int 1],some 2,5,7⟩ ∧
    again firstHold 2 1 3 = ({firstHold with fuel := 3,asks := 6},"trap") ∧
    again charged 1 2 0 = (charged,"deny") ∧
    again charged 2 3 0 = (charged,"deny") ∧
    again charged 2 2 0 = (⟨3,2,code,[],some 3,3,5⟩,"held") ∧
    again rewindSlot 3 1 0 = (rewindSlot,"reserve") ∧
    resume rewindSlot 2 = (rewindSlot,"deny") ∧
    drain rewindSlot.cap rewindSlot.rest rewindSlot.stack
      rewindSlot.fuel rewindSlot.asks = some [.int 1] := by decide

#print axioms mixed
end RenewalReserve
