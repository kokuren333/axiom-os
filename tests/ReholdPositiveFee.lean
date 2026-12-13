import AxiomVM.SessionEntry

/- Comparison only. Retry from the original code, even before the first hold.
   A completed retry is discarded. Closed is an input from the resume side.
   Unlike ReholdSettlement, reject zero quanta and distinguish refusals. -/
namespace ReholdPositiveFee
open AxiomLang AxiomVM AxiomVM.Kernel

structure Slot where
  code : List Instr
  cap : Nat
  gen : Nat := 0
  held : Option (List Instr × List Value × Nat) := none
  closed : Bool := false
  deriving DecidableEq

structure State where
  slot : Slot
  fuel : Nat
  paid : Nat := 0
  asks : Nat := 0
  runs : Nat := 0
  deriving DecidableEq

def receive (x : Raw) (fuel : Nat) : Option State := do
  let bs ← sessionBootRaw x
  let [p] := bs.rs.st.ready | none
  guard (p.env = [] ∧ p.stack = [])
  return { slot := { code := p.code, cap := p.maxStack }, fuel }

inductive Reason where
  | closed | stale | invalid | wide | budget | hold | drop | trap (t : Trap)
  deriving DecidableEq, Repr

abbrev Request := Nat × Nat × Nat

def check (s : State) (b q g : Nat) : Option Reason :=
  if s.slot.closed then some .closed
  else if g ≠ s.slot.gen then some .stale
  else if q = 0 ∨ s.slot.code = [] then some .invalid
  else if s.slot.cap < b then some .wide
  else if s.fuel < q then some .budget
  else none

def update (k : Slot) (b : Nat) : Partial → Slot × Reason
  | .done .. => (k,.drop)
  | .trapped t _ => (k,.trap t)
  | .suspended r a u =>
    ({k with cap := b, gen := k.gen+1, held := some (r,a,u)},.hold)

theorem preserve (k : Slot) (b u : Nat) (a : List Value) (t : Trap) :
    update k b (.done a u) = (k,.drop) ∧
    update k b (.trapped t u) = (k,.trap t) := ⟨rfl,rfl⟩

def retry (full : Bool) (s : State) (r : Request) : State × Reason × Nat :=
  let (b,q,g) := r
  match check s b q g with
  | some why => ({s with asks := s.asks+1},why,0)
  | none =>
    let p := execPartial b [] q s.slot.code []
    let fee := if full then q else p.used
    let z := update s.slot b p
    (⟨z.1,s.fuel-fee,s.paid+fee,s.asks+1,s.runs+1⟩,z.2,p.used)

def Inv (s a : State) (n : Nat) : Prop :=
  a.fuel + a.paid = s.fuel + s.paid ∧ a.slot.cap ≤ s.slot.cap ∧
  a.slot.code = s.slot.code ∧ a.asks = s.asks+n ∧
  s.runs ≤ a.runs ∧ a.runs + s.paid ≤ s.runs + a.paid

theorem one (full : Bool) (s : State) (r : Request) :
    Inv s (retry full s r).1 1 := by
  obtain ⟨b,q,g⟩ := r
  simp only [retry]
  split
  · simp [Inv]
  next h =>
    have ok : q ≠ 0 ∧ s.slot.code ≠ [] ∧ b ≤ s.slot.cap ∧ q ≤ s.fuel := by
      unfold check at h
      repeat' split at h <;> try contradiction
      all_goals simp_all
    have pos : 0 < (execPartial b [] q s.slot.code []).used := by
      obtain ⟨hq,hc,_⟩ := ok
      cases q <;> cases e : s.slot.code <;> try contradiction
      rw [execPartial]
      split
      · exact Nat.zero_lt_succ _
      · split <;> exact Nat.zero_lt_succ _
    have le := execPartial_used_le b [] q s.slot.code []
    cases e : execPartial b [] q s.slot.code [] <;>
      rw [e] at pos le <;> cases full <;> simp [Inv,update] <;> omega

theorem many (full : Bool) (rs : List Request) (s : State) :
    Inv s (rs.foldl (fun a r => (retry full a r).1) s) rs.length := by
  induction rs generalizing s with
  | nil => simp [Inv]
  | cons r rs ih =>
    have h := one full s r
    have i := ih (retry full s r).1
    simp only [Inv,List.foldl_cons,List.length_cons] at *
    exact ⟨i.1.trans h.1, Nat.le_trans i.2.1 h.2.1,
      i.2.2.1.trans h.2.2.1, by omega, by omega, by omega⟩

#print axioms many

def wrap : Nat → Raw → Raw
  | 0,x => x
  | n+1,x => .add (.litInt 0) (wrap n x)

def a := wrap 8 (.litInt 3)
def b := wrap 6 (.add (.add (.litInt 0) (.litInt 0)) (.litInt 3))
def zeros := List.replicate 8 (Instr.pushInt 0)

def received (x : Raw) (c : List Instr) (peak : Nat) : Bool :=
  match receive x 10 with
  | none => false
  | some s =>
    let run := fun cap => execPartial cap [] 17 s.slot.code []
    decide (x.weight = 20 ∧ s.slot.cap = 9 ∧ s.slot.code = c) &&
      match run peak, run (peak-1) with
      | .done [.int 3] 17, .trapped .stackOverflow _ => true
      | _,_ => false

#guard received a (zeros ++ [.pushInt 3] ++ List.replicate 8 .add) 9
#guard received b (zeros ++ [.add,.pushInt 3] ++ List.replicate 7 .add) 8
#guard (sessionBootRaw (wrap 8 (.litInt 4))).isNone

def pair (x : Raw) (n : Nat) (full : Bool) := do
  let s ← receive x n
  let (t,h,u) := retry full s (8,10,0)
  let (v,j,w) := retry full t (9,1,t.slot.gen)
  return (h,u,t.fuel,decide (t.slot = s.slot),j,w,v.fuel,v.slot.cap,
    v.slot.gen,v.asks,v.runs,decide (v.slot = t.slot))

def matrix := [10,11].flatMap fun n => [true,false].flatMap fun full =>
  [a,b].map fun x => pair x n full

#guard [10,11].all fun n => [true,false].all fun full =>
  let fee := if full then 10 else 9
  let ok := decide (fee < n)
  pair a n full == some (.trap .stackOverflow,9,n-fee,true,
    if ok then .hold else .budget,if ok then 1 else 0,n-fee-1,9,
    if ok then 1 else 0,2,if ok then 2 else 1,!ok) &&
  pair b n full == some (.hold,10,n-10,false,.wide,0,n-10,8,1,2,1,true)

-- Exercise refusal and rollback with a live suffix, including an actual resume.
def edges : Bool := Id.run do
  let some s := receive (wrap 1 (.litInt 3)) 5 | return false
  let (t,.hold,1) := retry false s (2,1,0) | return false
  let some (r,v,1) := t.slot.held | return false
  let .done [.int 3] 2 := execPartial t.slot.cap [] r.length r v | return false
  let closed := {t with slot := {t.slot with held := none, closed := true}}
  let refused := fun (x : State) req why =>
    decide (retry false x req = ({x with asks := x.asks+1},why,0))
  let (d,.drop,3) := retry false t (2,4,1) | return false
  let (e,.trap .stackOverflow,2) := retry false t (1,3,1) | return false
  return refused t (2,0,1) .invalid && refused t (2,1,0) .stale &&
    refused closed (2,1,1) .closed &&
    refused {s with slot := {s.slot with code := []}} (9,1,0) .invalid &&
    decide (d.slot = t.slot ∧ d.fuel = 1 ∧ e.slot = t.slot ∧ e.fuel = 2)

#guard edges
end ReholdPositiveFee
