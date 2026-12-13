import AxiomVM.Kernel

namespace ReholdOriginMatrix
open AxiomVM AxiomVM.Kernel
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

abbrev Code := List Instr
abbrev Held := Code × List Value × Nat

def hold (c : Code) (b q : Nat) : Option Held :=
  match execPartial b [] q c [] with
  | .suspended r s u => some (r,s,u)
  | _ => none

def tailCode : Code := [.pushInt 1,.add]
def digits : List Int := [1,2,3]
def programs : List Code :=
  digits.flatMap fun a =>
  digits.flatMap fun b =>
  digits.flatMap fun c =>
  if a = b ∨ b = c ∨ a = c then [] else
  [[Instr.pushInt c,.add],[.add,.pushInt c]].map fun middle =>
  [.pushInt a,.pushInt b] ++ middle ++ [.add] ++ tailCode

-- Measure the actual stack at each cut, including the first five pushes/adds.
def depths (c : Code) :=
  (List.range 5).map fun i => (hold c 3 (i+1)).map fun h => h.2.1.length

def peak (c : Code) := ((depths c).filterMap id).max?
def saved : Held := (tailCode,[.int 6],5)
def pairs := programs.flatMap fun x => programs.map fun y => (x,y)

def collision (x y : Code) : Bool :=
  decide (hold x 3 5 = hold y 3 5 ∧ peak x = peak y ∧ x ≠ y)

def counts :=
  (pairs.length,
   pairs.countP (fun (x,y) => decide (x = y)),
   pairs.countP (fun (x,y) => collision x y),
   pairs.countP (fun (x,y) => collision x y && (hold y 2 5).isSome))

def done7 : Partial → Bool
  | .done [.int 7] 7 => true
  | _ => false

def finishes : Option Held → Bool
  | none => false
  | some (r,s,u) =>
    match execPartial 2 [] r.length r s with
    | .done [.int 7] v => decide (u + v = 7 ∧ v = 2)
    | _ => false

def overflow3 : Partial → Bool
  | .trapped .stackOverflow 3 => true
  | _ => false

def row (c : Code) : Bool :=
  decide (hold c 3 5 = some saved) && finishes (hold c 3 5) &&
  done7 (execPartial 3 [] 7 c []) &&
  match peak c with
  | some 3 => decide (depths c = [some 1,some 2,some 3,some 2,some 1]) &&
              overflow3 (execPartial 2 [] 5 c []) && overflow3 (execPartial 2 [] 7 c [])
  | some 2 => decide (depths c = [some 1,some 2,some 1,some 2,some 1] ∧
                hold c 2 5 = some saved) && finishes (hold c 2 5) &&
              done7 (execPartial 2 [] 7 c [])
  | _ => false

theorem rows :
    programs.length = 12 ∧ programs.Nodup ∧ programs.all row = true ∧
    programs.countP (fun c => (hold c 2 5).isSome) = 6 := by decide +kernel

theorem matrix : counts = (144,12,60,30) := by decide +kernel

-- Even with the proposed program in hand, an observer of just the
-- original suspension, peak and full result cannot implement exact identity.
def x : Code := [.pushInt 1,.pushInt 2,.add,.pushInt 3,.add,.pushInt 1,.add]
def y : Code := [.pushInt 2,.pushInt 1,.add,.pushInt 3,.add,.pushInt 1,.add]

theorem witness :
    x ∈ programs ∧ y ∈ programs ∧ x ≠ y ∧ hold x 2 5 = some saved ∧
    hold y 2 5 = some saved ∧ depths x = depths y ∧
    execPartial 3 [] 7 x [] = .done [.int 7] 7 ∧
    execPartial 3 [] 7 y [] = .done [.int 7] 7 := by
  exact ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem impossible (f : Option Held → Option Nat → Partial → Code → Bool)
    (spec : ∀ a ∈ programs, ∀ d ∈ programs,
      f (hold a 3 5) (peak a) (execPartial 3 [] 7 a []) d =
        decide (a = d ∧ (hold d 2 5).isSome = true)) : False := by
  have h := (spec x witness.1 y witness.2.1).symm.trans
    (spec y witness.2.1 y witness.2.1)
  contradiction

-- An independently fixed grant per live slot. Empty environment and stack.
-- Only suspended runs replace the slot. No resume, accounting or close here.
structure Grant where
  code : Code
  cap : Nat

structure Slot where
  held : Held
  cap : Nat
  gen : Nat
  deriving DecidableEq

structure Request where
  code : Code
  cap : Nat
  gen : Nat
  quantum : Nat

def Linked (a : Grant) (s : Slot) : Prop :=
  s.cap ≤ a.cap ∧ ∃ q, hold a.code s.cap q = some s.held

def issue (a : Grant) (q : Nat) : Option Slot :=
  (hold a.code a.cap q).map fun h => ⟨h,a.cap,1⟩

theorem issued {a q s} (e : issue a q = some s) : Linked a s := by
  unfold issue at e
  cases h : hold a.code a.cap q with
  | none => simp [h] at e
  | some v =>
    simp [h] at e
    subst s
    exact ⟨Nat.le_refl _, q, h⟩

def attempt (a : Grant) (s : Slot) (r : Request) : Option Slot :=
  if r.code = a.code ∧ r.cap ≤ s.cap ∧ r.gen = s.gen then
    (hold r.code r.cap r.quantum).map fun h => ⟨h,r.cap,s.gen+1⟩
  else none

def nextSlot (a : Grant) (s : Slot) (r : Request) :=
  (attempt a s r).getD s

theorem rejected {a s r} (e : attempt a s r = none) : nextSlot a s r = s := by
  simp [nextSlot,e]

theorem accept {a s r t} :
    attempt a s r = some t ↔
    r.code = a.code ∧ r.cap ≤ s.cap ∧ r.gen = s.gen ∧
    hold a.code r.cap r.quantum = some t.held ∧
    t.cap = r.cap ∧ t.gen = s.gen+1 := by
  unfold attempt
  split
  next ok =>
    obtain ⟨hc,hb,hg⟩ := ok
    cases t
    cases he : hold a.code r.cap r.quantum <;>
      simp [hc,hb,hg,he,eq_comm]
  next no =>
    constructor
    · intro e; contradiction
    · intro h; exact False.elim (no ⟨h.1,h.2.1,h.2.2.1⟩)

-- Every prefix preserves replayability and can only lower the last cap.
-- Each successful request consumes exactly its current generation.
theorem chain (a : Grant) (rs : List Request) (s : Slot) (hs : Linked a s) :
    let t := rs.foldl (nextSlot a) s
    Linked a t ∧ t.cap ≤ s.cap ∧ s.gen ≤ t.gen := by
  induction rs generalizing s with
  | nil => exact ⟨hs,Nat.le_refl _,Nat.le_refl _⟩
  | cons r rs ih =>
    simp only [List.foldl_cons]
    cases e : attempt a s r with
    | none => rw [rejected e]; exact ih s hs
    | some t =>
      obtain ⟨_,hb,_,hh,ht,hg⟩ := accept.mp e
      have l : t.cap ≤ s.cap := ht ▸ hb
      have link : Linked a t := ⟨Nat.le_trans l hs.1,r.quantum,by rw [ht,hh]⟩
      have u := ih t link
      have n : nextSlot a s r = t := by simp [nextSlot,e]
      rw [n]
      exact ⟨u.1,Nat.le_trans u.2.1 l,Nat.le_trans (by omega : s.gen ≤ t.gen) u.2.2⟩

def initial : Slot := ⟨saved,3,1⟩
def narrow : Slot := ⟨saved,2,2⟩
def grant : Grant := ⟨x,3⟩
def refuses (a : Grant) (s : Slot) (r : Request) : Bool :=
  (attempt a s r).isNone && decide (nextSlot a s r = s)

theorem controls :
    issue grant 5 = some initial ∧ issue ⟨y,3⟩ 5 = some initial ∧
    attempt grant initial ⟨x,3,1,5⟩ = some ⟨saved,3,2⟩ ∧
    attempt grant initial ⟨x,2,1,5⟩ = some narrow ∧
    refuses grant initial ⟨y,2,1,5⟩ ∧
    attempt ⟨y,3⟩ initial ⟨y,2,1,5⟩ = some narrow ∧
    refuses grant initial ⟨x,4,1,5⟩ ∧
    refuses grant narrow ⟨x,3,2,5⟩ ∧
    refuses grant narrow ⟨x,2,1,5⟩ ∧
    refuses grant narrow ⟨x,2,2,7⟩ ∧
    refuses grant initial ⟨x,1,1,5⟩ := by decide

def guarded (p : Code × Code) :=
  attempt ⟨p.1,3⟩ initial ⟨p.2,2,1,5⟩

theorem allPairs :
    pairs.countP (fun p => (guarded p).isSome) = 6 ∧
    pairs.all (fun p => decide (guarded p =
      if p.1 = p.2 ∧ peak p.2 = some 2 then some narrow else none)) = true := by
  decide +kernel

-- A token consumed once cannot be used again, even after intervening
-- successful, rejected or trapping re-holds under the same grant.
theorem spent {a s r t} (hs : Linked a s) (e : attempt a s r = some t)
    (rs : List Request) (later : Request) (old : later.gen = r.gen) :
    let u := rs.foldl (nextSlot a) t
    attempt a u later = none ∧ nextSlot a u later = u := by
  obtain ⟨_,hb,hr,hh,ht,hg⟩ := accept.mp e
  have link : Linked a t :=
    ⟨Nat.le_trans (by rw [ht]; exact hb) hs.1,r.quantum,by rw [ht,hh]⟩
  have le := (chain a rs t link).2.2
  have ne : later.gen ≠ (rs.foldl (nextSlot a) t).gen := by omega
  have fail : attempt a (rs.foldl (nextSlot a) t) later = none := by
    simp [attempt,ne]
  exact ⟨fail,rejected fail⟩

#print axioms rows
#print axioms spent
#print axioms matrix
#print axioms witness
#print axioms impossible
#print axioms issued
#print axioms rejected
#print axioms accept
#print axioms chain
#print axioms controls
#print axioms allPairs
end ReholdOriginMatrix
