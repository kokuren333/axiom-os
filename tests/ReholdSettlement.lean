import AxiomVM.SessionEntry
import AxiomProofs.CompileDepthTail

/- Comparison only. Unlike CompletionReserve, no future work is reserved.
   A grant is a trusted input, scoped to the same immutable program.
   Only commit publishes a value. A dropped VM result is diagnostic. -/
namespace ReholdSettlement
open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.CompileDepthTail

inductive Policy | full | refund | close deriving DecidableEq, Repr
inductive Op
  | retry (generation bound quantum : Nat)
  | resume (generation bound : Nat)
  | grant (generation : Nat)
inductive Event
  | deny | hold | grant | trap (t : Trap) | abort (t : Trap)
  | drop (v : List Value) | commit (v : List Value)
  deriving DecidableEq, Repr

def wins : Event → Nat | .commit _ => 1 | _ => 0
def grants : Event → Nat | .grant => 1 | _ => 0

structure Held where
  code : List Instr
  stack : List Value
  used : Nat

structure Slot (c : List Instr) where
  g : Nat
  b : Nat
  k : Option Held
  origin : ∀ h, k = some h →
    ∃ q, execPartial b [] q c [] = .suspended h.code h.stack h.used

variable {c : List Instr}
def live (s : Slot c) := s.k.isSome.toNat
def shut (s : Slot c) (b : Nat) : Slot c := ⟨s.g+1,b,none,by simp⟩

structure Step (s : Slot c) (f : Nat) where
  next : Slot c
  event : Event
  fee : Nat
  work : Nat
  ok : work ≤ fee ∧ fee ≤ f ∧ next.b ≤ s.b ∧
    wins event + live next ≤ live s + grants event

def deny (s : Slot c) (f : Nat) : Step s f :=
  ⟨s,.deny,0,0,by simp [wins,grants]⟩

def act (p : Policy) (s : Slot c) (f : Nat) : Op → Step s f
  | .grant g =>
    if g = s.g ∧ s.k.isSome = false then
      match z : execPartial s.b [] 0 c [] with
      | .suspended r a u =>
        ⟨⟨s.g+1,s.b,some ⟨r,a,u⟩,by
            intro h e
            cases e
            exact ⟨0,z⟩⟩,.grant,0,0,by simp [wins,grants,live]⟩
      | _ => deny s f
    else deny s f
  | .retry g b q =>
    if h : g = s.g ∧ b ≤ s.b ∧ s.k.isSome = true ∧ q ≤ f then
      have w := execPartial_used_le b [] q c []
      match z : execPartial b [] q c [] with
      | .suspended r a u =>
        ⟨⟨s.g+1,b,some ⟨r,a,u⟩,by
            intro k e
            cases e
            exact ⟨q,z⟩⟩,.hold,(if p = .full then q else u),u,by
          simp [z,Partial.used] at w
          simp [wins,grants,live,h.2.2.1]
          split <;> omega⟩
      | .trapped t u =>
        ⟨s,.trap t,(if p = .full then q else u),u,by
          simp [z,Partial.used] at w
          simp [wins,grants]
          split <;> omega⟩
      | .done v u =>
        if p = .close then
          ⟨shut s b,.commit v,u,u,by
            simp [z,Partial.used] at w
            simp [wins,grants,shut,live,h.2.2.1]
            omega⟩
        else
          ⟨s,.drop v,(if p = .full then q else u),u,by
            simp [z,Partial.used] at w
            simp [wins,grants]
            split <;> omega⟩
    else deny s f
  | .resume g b =>
    match z : s.k with
    | none => deny s f
    | some k =>
      if h : g = s.g ∧ b = s.b ∧
          (k.stack.length : Int) + peakDepth k.code ≤ (s.b : Int) ∧
          k.code.length ≤ f then
        have w := execPartial_used_le s.b [] k.code.length k.code k.stack
        match y : execPartial s.b [] k.code.length k.code k.stack with
        | .done v u =>
          ⟨shut s s.b,.commit v,u,u,by
            simp [y,Partial.used] at w
            simp [wins,grants,shut,live,z]
            omega⟩
        | .trapped t u =>
          ⟨shut s s.b,.abort t,u,u,by
            simp [y,Partial.used] at w
            simp [wins,grants,shut,live,z]
            omega⟩
        | .suspended _ _ u =>
          ⟨s,.hold,u,u,by
            simp [y,Partial.used] at w
            simp [wins,grants]
            omega⟩
      else deny s f

structure Trace (code : List Instr) where
  s : Slot code
  left : Nat
  fees : Nat
  work : Nat
  log : List Event

def run (p : Policy) (s : Slot c) (f : Nat) : Nat → List Op → Trace c
  | 0,_ | _+1,[] => ⟨s,f,0,0,[]⟩
  | n+1,o::os =>
    let d := act p s f o
    let r := run p d.next (f-d.fee) n os
    ⟨r.s,r.left,d.fee+r.fees,d.work+r.work,d.event::r.log⟩

theorem safe (p : Policy) (s : Slot c) (f n : Nat) (os : List Op) :
    let r := run p s f n os
    r.left+r.fees = f ∧ r.work ≤ r.fees ∧ r.s.b ≤ s.b ∧
    r.log.length = min n os.length ∧
    (r.log.map wins).sum + live r.s ≤ live s + (r.log.map grants).sum := by
  induction n generalizing s f os with
  | zero => simp [run]
  | succ n ih =>
    cases os with
    | nil => simp [run]
    | cons o os =>
      have z := (act p s f o).ok
      have w := ih (act p s f o).next (f-(act p s f o).fee) os
      dsimp only at w
      simp only [run,List.length_cons,List.map_cons,List.sum_cons]
      omega

theorem once (p : Policy) (s : Slot c) (f n : Nat) (os : List Op)
    (h : ((run p s f n os).log.map grants).sum = 0) :
    ((run p s f n os).log.map wins).sum ≤ 1 := by
  have z := (safe p s f n os).2.2.2.2
  have w : live s ≤ 1 := by
    unfold live
    cases s.k.isSome <;> decide
  omega

theorem provenance (p : Policy) (s : Slot c) (f n : Nat) (os : List Op)
    (k : Held) (h : (run p s f n os).s.k = some k) :
    ∃ q, execPartial (run p s f n os).s.b [] q c [] =
      .suspended k.code k.stack k.used :=
  (run p s f n os).s.origin k h

#print axioms act
#print axioms safe
#print axioms once
#print axioms provenance

def code : List Instr := [.pushInt 0,.pushInt 0,.add]
def zero := [Value.int 0]
def initial : Slot code :=
  ⟨1,9,some ⟨code.drop 1,zero,1⟩,by
    intro k h
    cases h
    exact ⟨1,rfl⟩⟩

def receiver : Option (List Instr × Nat × List Instr × List Value × Nat) := do
  let bs ← sessionBootRaw (.add (.litInt 0) (.litInt 0))
  let [p] := bs.rs.st.ready | none
  guard (p.env = [] ∧ p.stack = [] ∧ p.maxStack = 9)
  let (st,u) := runBootSession 1 1 3 bs
  let [r] := st.ready | none
  return (p.code,r.maxStack,r.code,r.stack,u)

example : receiver = some (code,9,code.drop 1,zero,1) := by decide
example : execPartial 1 [] 3 code [] = .trapped .stackOverflow 2 := rfl
example : execPartial 2 [] 3 code [] = .done zero 3 := rfl
example : execPartial 9 [] 2 (code.drop 1) zero = .done zero 2 := rfl

def view (r : Trace c) :=
  (r.log,r.left,r.fees,r.work,r.s.g,r.s.b,live r.s)

def matrix := [Policy.full,.refund,.close].flatMap fun p =>
  [1,2].flatMap fun b => [4,5].map fun f =>
    view (run p initial f 2 [.retry 1 b 3,.resume 1 9])

-- Each row records events, balance, fees, work, generation, bound and liveness.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem rows : matrix = [
    ([.trap .stackOverflow,.deny],1,3,2,1,9,1),
    ([.trap .stackOverflow,.commit zero],0,5,4,2,9,0),
    ([.drop zero,.deny],1,3,3,1,9,1),
    ([.drop zero,.commit zero],0,5,5,2,9,0),
    ([.trap .stackOverflow,.commit zero],0,4,4,2,9,0),
    ([.trap .stackOverflow,.commit zero],1,4,4,2,9,0),
    ([.drop zero,.deny],1,3,3,1,9,1),
    ([.drop zero,.commit zero],0,5,5,2,9,0),
    ([.trap .stackOverflow,.commit zero],0,4,4,2,9,0),
    ([.trap .stackOverflow,.commit zero],1,4,4,2,9,0),
    ([.commit zero,.deny],1,3,3,2,2,0),
    ([.commit zero,.deny],2,3,3,2,2,0)] := rfl

def edges : List Op :=
  [.retry 1 2 0,.retry 1 2 1,.resume 1 2,.retry 2 9 1,.grant 2,
   .resume 2 2,.retry 3 2 0,.grant 2,.grant 3,.resume 2 2,.resume 4 2]

example : view (run .close initial 6 11 edges) =
    ([.hold,.deny,.deny,.deny,.deny,.commit zero,.deny,.deny,.grant,.deny,
      .commit zero],0,6,6,5,2,0) := by decide
example : view (run .close initial 0 1 [.retry 1 2 0,.retry 2 1 0]) =
    ([.hold],0,0,0,2,2,1) := by decide
-- A successful hold can still fail the subsequent peak check.
example : view (run .close initial 5 2 [.retry 1 1 1,.resume 2 1]) =
    ([.hold,.deny],4,1,1,2,1,1) := by decide
example : view (run .close initial 2 2 [.retry 1 1 3,.resume 1 9]) =
    ([.deny,.commit zero],0,2,2,2,9,0) := by decide

def single : Slot [.pushInt 0] :=
  ⟨1,9,some ⟨[.pushInt 0],[],0⟩,by
    intro k h
    cases h
    exact ⟨0,rfl⟩⟩
example : (sessionBootRaw (.litInt 0)).map
    (fun bs => bs.rs.st.ready.map (·.code)) = some [[.pushInt 0]] := by decide

def tiny (p : Policy) :=
  (run p single 2 2 [.retry 1 1 2,.resume 1 9]).log

def publishDrops : Event → Event
  | .drop v => .commit v
  | e => e

theorem separation :
    tiny .full = [.drop zero,.deny] ∧
    tiny .refund = [.drop zero,.commit zero] ∧
    tiny .close = [.commit zero,.deny] ∧
    ((tiny .refund).map publishDrops).map wins = [1,1] ∧
    (tiny .refund).map grants = [0,0] := by decide

#print axioms rows
#print axioms separation
end ReholdSettlement
