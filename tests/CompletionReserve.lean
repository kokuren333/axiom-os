import AxiomVM.SessionEntry
import AxiomProofs.CompileDepthTail

/- A receiver-specific cost certificate. The predictor does not call the VM.
   One ticket is reserved for a matching resume while the slot is live.
   Single authorization, sequential transitions, no history charge. -/
namespace CompletionReserve
open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.CompileDepthTail
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def program : List Instr := [.pushInt 0, .pushInt 3, .add]
def answer := [Value.int 3]

structure Held where
  rest : List Instr
  stack : List Value
  deriving DecidableEq, Repr

def first : Held := ⟨program.drop 1, [.int 0]⟩

def fromReceiver : Option (Nat × Held × Nat) := do
  let bs ← sessionBootRaw (.add (.litInt 0) (.litInt 3))
  let [p] := bs.rs.st.ready | none
  guard (p.code = program ∧ p.env = [] ∧ p.stack = [] ∧ p.maxStack = 9)
  let (st,u) := runBootSession 1 1 3 bs
  let [r] := st.ready | none
  return (r.maxStack, ⟨r.code,r.stack⟩, u)

theorem receiver : fromReceiver = some (9,first,1) := by decide

def fits (b : Nat) (h : Held) : Bool :=
  decide (h.stack.length ≤ b ∧ (h.stack.length : Int) + peakDepth h.rest ≤ (b : Int))

def resumeVM (b : Nat) (h : Held) :=
  execPartial b [] h.rest.length h.rest h.stack

def ready (b : Nat) (h : Held) : Bool :=
  fits b h && match resumeVM b h with
    | .done v u => decide (v = answer ∧ u = h.rest.length)
    | _ => false

inductive Event where
  | deny | trap (t : Trap) | unfit | held | commit (v : List Value)
  deriving Repr, DecidableEq

inductive Change where
  | keep (e : Event)
  | replace (h : Held)
  | finish (v : List Value)
  deriving Repr, DecidableEq

def post (b : Nat) : Partial → Change
  | .trapped t _ => .keep (.trap t)
  | .done v _ => .finish v
  | .suspended r a _ =>
    if fits b ⟨r,a⟩ then .replace ⟨r,a⟩ else .keep .unfit

-- none selects the old suffix. Some 0 means no more work is needed.
def forecast (b q : Nat) : Nat × Option Nat :=
  if b ≥ 2 then (q, some (3-q)) else (min q (b+1), none)

def check (b q : Nat) : Bool :=
  let r := execPartial b [] q program []
  let (u,k) := forecast b q
  decide (r.used = u) && match post b r with
    | .keep e => decide (k = none) &&
      (match e with | .trap _ | .unfit => true | _ => false)
    | .replace h => decide (k = some h.rest.length) && ready b h
    | .finish v => decide (k = some 0 ∧ v = answer)

theorem certificate : ∀ b : Fin 10, ∀ q : Fin 4, check b q = true := by decide

structure Slot where
  g : Nat
  b : Nat
  h : Option Held
  deriving Repr, DecidableEq

def start : Slot := ⟨1,9,some first⟩
def need (s : Slot) := match s.h with
  | none => 0
  | some h => h.rest.length

def live (s : Slot) := s.h.isSome.toNat
def valid (s : Slot) := ∀ h, s.h = some h → ready s.b h = true

structure Out where
  s : Slot
  e : Event
  u : Nat
  deriving Repr, DecidableEq

def publish (s : Slot) (b u : Nat) : Change → Out
  | .keep e => ⟨s,e,u⟩
  | .replace h => ⟨⟨s.g+1,b,some h⟩,.held,u⟩
  | .finish v => ⟨⟨s.g+1,b,none⟩,.commit v,u⟩

def attempt (s : Slot) (b q : Nat) : Out :=
  let r := execPartial b [] q program []
  publish s b r.used (post b r)

def reserve (s : Slot) (b q : Nat) :=
  let (u,k) := forecast b q
  u + k.getD (need s)

def win : Event → Nat
  | .commit _ => 1
  | _ => 0

def Good (s : Slot) (f : Nat) (o : Out) :=
  valid o.s ∧ o.u + need o.s ≤ f ∧ o.s.b ≤ s.b ∧
  win o.e + live o.s = live s ∧ (∀ v, o.e = .commit v → v = answer)

theorem funded (s : Slot) (f b q : Nat) (v : valid s) (l : live s = 1)
    (n : b ≤ s.b) (hb : b < 10) (hq : q < 4) (pay : reserve s b q ≤ f) :
    Good s f (attempt s b q) := by
  have a : check b q = true := certificate ⟨b,hb⟩ ⟨q,hq⟩
  unfold reserve at pay
  unfold check at a
  unfold attempt
  cases p : forecast b q with
  | mk u k =>
    simp only [p, Bool.and_eq_true, decide_eq_true_eq] at a pay
    obtain ⟨hu,h⟩ := a
    dsimp only
    rw [hu]
    cases z : post b (execPartial b [] q program []) with
    | keep e =>
      cases e <;> simp [z] at h <;>
        simp_all [Good,publish,win]
    | replace h' =>
      simp [z] at h
      simp [Good,publish,valid,need,live,win,h.2,n]
      simp [h.1] at pay
      exact ⟨pay,l.symm⟩
    | finish w =>
      simp [z] at h
      simp [Good,publish,valid,need,live,win,n,h.2]
      simp [h.1] at pay
      exact ⟨pay,l.symm⟩

inductive Request where
  | retry (g b q : Nat) (code : List Instr)
  | resume (g b : Nat)
  deriving Repr

def deny (s : Slot) : Out := ⟨s,.deny,0⟩

def resume (s : Slot) (h : Held) : Out :=
  match resumeVM s.b h with
  | .done v u => publish s s.b u (.finish v)
  | .trapped t u => ⟨s,.trap t,u⟩
  | .suspended _ _ u => ⟨s,.unfit,u⟩

theorem canFinish (s : Slot) (h : Held) (v : valid s) (z : s.h = some h) :
    fits s.b h = true ∧ resume s h =
      ⟨⟨s.g+1,s.b,none⟩,.commit answer,h.rest.length⟩ := by
  have a := v h z
  unfold ready at a
  unfold resume
  cases r : resumeVM s.b h <;> simp [r] at a
  simp [publish,a]

def dispatch (s : Slot) (f : Nat) : Request → Out
  | .retry g b q code =>
    if g = s.g ∧ b ≤ s.b ∧ b < 10 ∧ q < 4 ∧ code = program ∧
        live s = 1 ∧ q ≤ f ∧ reserve s b q ≤ f then attempt s b q
    else deny s
  | .resume g b =>
    match s.h with
    | none => deny s
    | some h =>
      if g = s.g ∧ b = s.b ∧ fits b h ∧ h.rest.length ≤ f then resume s h
      else deny s

theorem single (s : Slot) (f : Nat) (r : Request) (v : valid s) (p : need s ≤ f) :
    Good s f (dispatch s f r) := by
  have d : Good s f (deny s) := by simp [Good,deny,v,p,win]
  cases r with
  | retry g b q c =>
    simp only [dispatch]
    split
    · rename_i a
      obtain ⟨_,n,hb,hq,_,l,_,pay⟩ := a
      exact funded s f b q v l n hb hq pay
    · exact d
  | resume g b =>
    simp only [dispatch]
    cases z : s.h with
    | none => exact d
    | some h =>
      dsimp only
      split
      · rw [(canFinish s h v z).2]
        simp [need,z] at p
        simp [Good,valid,need,win,live,z,p]
      · exact d

-- n ordinary tickets and one separate final resume ticket.
-- When n reaches zero the ordinary queue stops, even on invalid input.
structure Total where
  s : Slot
  left : Nat
  work : Nat
  events : List Event
  deriving Repr, DecidableEq

def run (s : Slot) (f : Nat) : Nat → List Request → Total
  | 0, _ | _+1, [] => ⟨s,f,0,[]⟩
  | n+1, r::rs =>
    let o := dispatch s f r
    let t := run o.s (f-o.u) n rs
    ⟨t.s,t.left,o.u+t.work,o.e::t.events⟩

theorem sequence (s : Slot) (f n : Nat) (rs : List Request)
    (v : valid s) (p : need s ≤ f) :
    let t := run s f n rs
    t.left + t.work = f ∧ t.events.length = min n rs.length ∧
    t.s.b ≤ s.b ∧ (t.events.map win).sum + live t.s = live s ∧
    valid t.s ∧ need t.s ≤ t.left ∧
    (∀ w, Event.commit w ∈ t.events → w = answer) := by
  induction n generalizing s f rs with
  | zero => simp [run,v,p]
  | succ n ih =>
    cases rs with
    | nil => simp [run,v,p]
    | cons r rs =>
      obtain ⟨a,b,c,d,e⟩ := single s f r v p
      have z := ih (dispatch s f r).s (f-(dispatch s f r).u) rs a (by omega)
      dsimp only at z
      simp only [run,List.length_cons,List.map_cons,List.sum_cons,List.mem_cons]
      refine ⟨by omega,by omega,by omega,by omega,z.2.2.2.2.1,z.2.2.2.2.2.1,?_⟩
      intro w hw
      rcases hw with eq | mem
      · exact e w eq.symm
      · exact z.2.2.2.2.2.2 w mem

theorem finalTicket (s : Slot) (f n : Nat) (rs : List Request)
    (v : valid s) (p : need s ≤ f) :
    let t := run s f n rs
    (t.events.map win).sum ≤ 1 ∧
    ∀ h, t.s.h = some h →
      dispatch t.s t.left (.resume t.s.g t.s.b) =
        ⟨⟨t.s.g+1,t.s.b,none⟩,.commit answer,h.rest.length⟩ := by
  have z := sequence s f n rs v p
  dsimp only at z ⊢
  have l : live s ≤ 1 := by unfold live; cases s.h.isSome <;> decide
  refine ⟨by omega,?_⟩
  intro h eq
  have a := canFinish _ h z.2.2.2.2.1 eq
  have b := z.2.2.2.2.2.1
  simp [need,eq] at b
  simp [dispatch,eq,a.1,b,a.2]

theorem initial : valid start ∧ need start = 2 := by
  simp [valid,start,need,first]
  decide

#print axioms receiver
#print axioms certificate
#print axioms funded
#print axioms sequence
#print axioms finalTicket
-- Trusted driver spends its dedicated ticket only if the slot is live.
def drain (t : Total) : Total :=
  match t.s.h with
  | none => t
  | some _ =>
    let o := dispatch t.s t.left (.resume t.s.g t.s.b)
    ⟨o.s,t.left-o.u,t.work+o.u,t.events ++ [o.e]⟩

theorem scheduled (s : Slot) (f n : Nat) (rs : List Request)
    (v : valid s) (p : need s ≤ f) (l : live s = 1) :
    let t := drain (run s f n rs)
    t.left + t.work = f ∧ t.events.length ≤ n+1 ∧ t.s.b ≤ s.b ∧
      live t.s = 0 ∧ (t.events.map win).sum = 1 ∧
      (∀ w, Event.commit w ∈ t.events → w = answer) := by
  have z := sequence s f n rs v p
  have a := finalTicket s f n rs v p
  dsimp only at z a ⊢
  generalize run s f n rs = t at z a ⊢
  obtain ⟨money,len,stamp,once,_,paid,correct⟩ := z
  cases eq : t.s.h with
  | none =>
    rw [l] at once
    simp [live,eq] at once
    simp [drain,eq,live,money,stamp]
    exact ⟨by omega,once,correct⟩
  | some h =>
    have d := a.2 h eq
    simp [need,eq] at paid
    rw [l] at once
    simp [live,eq] at once
    simp [drain,eq,d,live,stamp,win]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro w hw
    rcases hw with mem | eq'
    · exact correct w mem
    · exact eq'

#print axioms scheduled

def H (g b q : Nat) := Request.retry g b q program

-- The post-only experiment grants one extra matching resume if still live.
def possible (s : Slot) (f : Nat) (o : Out) : Bool :=
  o.u ≤ f && (o.e == .commit answer ||
    (live s == 1 && (dispatch o.s (f-o.u) (.resume o.s.g o.s.b)).e == .commit answer))

structure Row where
  f : Nat
  b : Nat
  q : Nat
  event : Event
  used : Nat
  suffix : Nat
  uniform : Bool
  postOK : Bool
  accepted : Bool
  deriving Repr

def row (f b q : Nat) : Row :=
  let o := attempt start b q
  ⟨f,b,q,o.e,o.u,need o.s,decide (q+2 ≤ f),possible start f o,
    (dispatch start f (H 1 b q)).e != .deny⟩

def matrix : List Row :=
  [2,3,4,5].flatMap fun f => [1,2].flatMap fun b =>
    ([1,2,3].filter (· ≤ f)).map (row f b)

theorem counts :
    matrix.length = 22 ∧ (matrix.filter Row.uniform).length = 12 ∧
    (matrix.filter Row.postOK).length = 16 ∧
    (matrix.filter Row.accepted).length = 16 ∧
    matrix.all (fun r => r.postOK == r.accepted && (!r.uniform || r.accepted)) = true ∧
    ((matrix.filter fun r => r.accepted && !r.uniform).map fun r => (r.f,r.b,r.q)) =
      [(3,2,2),(3,2,3),(4,1,3),(4,2,3)] := by decide

-- Short suffix: reserving the old suffix only can also under-reserve.
def shortSlot : Slot := ⟨2,2,some ⟨[.add],[.int 3,.int 0]⟩⟩
example : run start 4 1 [H 1 2 2] = ⟨shortSlot,2,2,[.held]⟩ := by decide

def misses : List (Nat × Nat) :=
  [1,2,3,4,5].flatMap fun f =>
    ([0,1,2,3].filter fun q => decide (q + need shortSlot ≤ f) &&
      !possible shortSlot f (attempt shortSlot 2 q)).map fun q => (f,q)

theorem underReserve : misses = [(1,0),(2,0),(2,1)] := by decide

example : run start 3 3 [H 1 2 2,H 2 2 0,.resume 2 2] =
    ⟨⟨3,2,none⟩,0,3,[.held,.deny,.commit answer]⟩ := by decide
example : run start 5 3 [H 1 2 2,H 2 1 3,.resume 2 2] =
    ⟨⟨3,2,none⟩,0,5,[.held,.trap .stackOverflow,.commit answer]⟩ := by decide

def edges : List Request :=
  [H 1 2 0,H 1 2 1,.resume 1 2,.retry 2 2 1 [.pushInt 0,.pushInt 0,.add],
   H 2 9 2,H 2 1 1,H 2 1 3,.resume 2 2,H 3 2 0,.resume 2 2]
example : run start 6 10 edges =
    ⟨⟨3,2,none⟩,0,6,[.held,.deny,.deny,.deny,.deny,.unfit,.trap .stackOverflow,
      .commit answer,.deny,.deny]⟩ := by decide
example : run start 3 1 [H 1 2 0,.resume 2 2] =
    ⟨⟨2,2,some ⟨program,[]⟩⟩,3,0,[.held]⟩ := by decide
example : run start 2 1 [H 0 1 2,.resume 1 9] = ⟨start,2,0,[.deny]⟩ := by decide
example : run start 3 2 [H 1 2 3,.resume 1 9] =
    ⟨⟨2,2,none⟩,0,3,[.commit answer,.deny]⟩ := by decide
example : (dispatch start 9 (H 1 2 4)).e = .deny ∧
    (dispatch start 2 (H 1 0 1)).e = .deny ∧
    (dispatch start 3 (H 1 0 1)).e = .trap .stackOverflow := by decide

#print axioms counts
#print axioms underReserve
#eval matrix
#eval misses
#eval run start 6 10 edges
end CompletionReserve

namespace CompletionReserve.TickBridge
open AxiomLang AxiomVM AxiomVM.Kernel
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

-- Split a known successful run at an arbitrary effective quantum.
theorem cut (b : Nat) (e v : List Value) (c : List Instr) (a : List Value)
    (ok : execPartial b e c.length c a = .done v c.length) (q : Nat) :
    (c.length ≤ q ∧ execPartial b e q c a = .done v c.length) ∨
    (q < c.length ∧ ∃ r t, execPartial b e q c a = .suspended r t q ∧
      r.length + q = c.length ∧ execPartial b e r.length r t = .done v r.length) := by
  induction c generalizing a q with
  | nil => simp [execPartial] at ok; simp [execPartial,ok]
  | cons i c ih =>
    cases q with
    | zero => exact .inr ⟨by simp,_,_,rfl,rfl,ok⟩
    | succ q =>
      simp only [List.length_cons, execPartial] at ok ⊢
      cases hs : step b e i a with
      | error => simp [hs] at ok
      | ok t =>
        simp only [hs] at ok
        cases h : execPartial b e c.length c t <;> simp [h] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rcases ih t h q with ⟨l,d⟩ | ⟨l,r,s,d,m,g⟩
        · exact .inl ⟨by omega,by simp [d]⟩
        · exact .inr ⟨by omega,r,s,by simp [d],by omega,g⟩

theorem idle (q n f : Nat) (st : KernelState) (h : st.ready = []) :
    runBudget q n f st = (st,0) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | zero => rfl
    | succ f => simp [runBudget,tickUsed,tick,h,ih]

def finishState (st : KernelState) (pid : Nat) (v : List Value) :=
  {st with ready := [], finished := (pid,v)::st.finished}

-- No competitors or external changes between ticks. All other fields are preserved.
theorem exactWindow (st : KernelState) (p : Process) (v : List Value)
    (single : st.ready = [p]) (pos : 0 < p.code.length)
    (ok : execPartial p.maxStack p.env p.code.length p.code p.stack =
      .done v p.code.length) (q n f : Nat) :
    runBudget q n f st = (finishState st p.pid v,p.code.length) ↔
      p.code.length ≤ f ∧ p.code.length ≤ n*q := by
  constructor
  · intro h
    have x := runBudget_spent_le_budget q n f st
    have y := runBudget_spent_le_ticks_mul q n f st
    rw [h] at x y
    exact ⟨x,y⟩
  · induction n generalizing f st p with
    | zero => intro h; rw [Nat.zero_mul] at h; omega
    | succ n ih =>
      intro h
      cases f with
      | zero => omega
      | succ f =>
        rw [Nat.succ_mul] at h
        simp only [runBudget,tickUsed,tick,single]
        rcases cut _ _ _ _ _ ok (min q (f+1)) with ⟨_,d⟩ | ⟨l,r,t,d,m,g⟩
        · simp only [d,Partial.used]
          rw [idle _ _ _ _ rfl]
          simp [finishState]
        · let p' := {p with code := r, stack := t}
          let st' := {st with ready := [p']}
          have sub := ih st' p' rfl (show 0 < r.length by omega) g
            (f+1-min q (f+1)) (by change r.length ≤ _ ∧ r.length ≤ _; omega)
          simp only [d,Partial.used,List.nil_append]
          rw [sub]
          exact congrArg (fun k => (finishState st p.pid v,k)) (by change _ + r.length = _; omega)

#print axioms exactWindow

-- Lift the comparison model's final ticket to a restored singleton.
-- The caller must establish provenance and exclusive ownership separately.
theorem ticket (s : Slot) (h : Held) (bs : BootSession) (p : Process)
    (v : valid s) (held : s.h = some h) (positive : 0 < h.rest.length)
    (one : bs.rs.st.ready = [p]) (code : p.code = h.rest)
    (env : p.env = []) (stack : p.stack = h.stack) (bound : p.maxStack = s.b)
    (q n f : Nat) (funded : need s ≤ f) :
    dispatch s f (.resume s.g s.b) =
      ⟨⟨s.g+1,s.b,none⟩,.commit answer,h.rest.length⟩ ∧
    (runBootSession q n f bs = (finishState bs.rs.st p.pid answer,h.rest.length) ↔
      h.rest.length ≤ n*q) := by
  have z := canFinish s h v held
  simp [need,held] at funded
  constructor
  · simpa [dispatch,held,z.1,funded] using z.2
  · have good := v h held
    unfold ready resumeVM at good
    have ok : execPartial p.maxStack p.env p.code.length p.code p.stack =
        .done answer p.code.length := by
      rw [code,env,stack,bound]
      cases d : execPartial s.b [] h.rest.length h.rest h.stack <;> simp [d] at good
      simp [good]
    have w := exactWindow _ _ _ one (by rwa [code]) ok q n f
    rw [code] at w
    simpa only [runBootSession,runRestored,funded,true_and] using w

#print axioms ticket

def input : Raw := .add (.litInt 0) (.litInt 3)
def proc (b : Nat) (h : Held) : Process := ⟨1,h.rest,[],h.stack,[],b⟩
def image (b : Nat) (h : Held) : KernelState :=
  {artifactState program with ready := [proc b h]}
def second : Held := ⟨[.add],[.int 3,.int 0]⟩
def finalSt := finishState (image 9 first) 1 answer

-- Re-admit the actual output of the first tick. Never refill its budget here.
def again (q n f : Nat) : Option (KernelState × Nat) := do
  let (st,_) ← sessionRunRaw 1 1 3 input
  let bs ← bootSession st
  return runBootSession q n f bs

theorem boundaries :
    sessionRunRaw 1 1 3 input = some (image 9 first,1) ∧
    again 0 2 2 = some (image 9 first,0) ∧
    again 1 0 2 = some (image 9 first,0) ∧
    again 2 1 0 = some (image 9 first,0) ∧
    again 1 1 2 = some (image 9 second,1) ∧
    again 3 2 1 = some (image 9 second,1) ∧
    again 1 2 2 = some (finalSt,2) ∧
    again 2 1 2 = some (finalSt,2) ∧
    again 3 1 3 = some (finalSt,2) ∧
    again 1 3 3 = some (finalSt,2) ∧
    sessionRunRaw 2 1 2 input = some (image 9 second,2) ∧
    sessionRunRaw 1 3 3 input = some (finalSt,3) ∧
    sessionRunRaw 1 3 3 (.litBool true) = none := by
  repeat' first | constructor | rfl

def restoredRun (st : KernelState) := (bootSession st).map (runBootSession 2 1 2)

-- A structural restore need not carry the original computation.
theorem contrasts :
    restoredRun (image 2 first) = some (finalSt,2) ∧
    restoredRun (image 1 first) =
      some ({image 1 first with ready := [], trapped := [(1,.stackOverflow)]},1) ∧
    restoredRun (image 0 first) = none ∧
    restoredRun (image 9 ⟨[.pushInt 3,.add],[.int 1]⟩) =
      some (finishState (image 9 first) 1 [.int 4],2) ∧
    restoredRun (image 9 ⟨[.pushInt 1,.pushInt 2,.add],[]⟩) =
      some (image 9 ⟨[.add],[.int 2,.int 1]⟩,2) ∧
    restoredRun finalSt = some (finalSt,0) ∧
    runBudget 2 1 0 (image 9 ⟨[],answer⟩) = (image 9 ⟨[],answer⟩,0) ∧
    runBudget 2 1 1 (image 9 ⟨[],answer⟩) = (finalSt,0) := by
  repeat' first | constructor | rfl

theorem policy :
    dispatch start 2 (.resume 0 9) = deny start ∧
    dispatch start 2 (.resume 1 2) = deny start ∧
    dispatch start 1 (.resume 1 9) = deny start ∧
    dispatch start 4 (.retry 1 2 2 [.pushInt 1,.pushInt 2,.add]) = deny start ∧
    dispatch start 2 (H 1 1 1) = deny start ∧
    dispatch start 3 (H 1 1 1) = ⟨start,.unfit,1⟩ ∧
    dispatch start 4 (H 1 1 2) = ⟨start,.trap .stackOverflow,2⟩ ∧
    dispatch start 3 (H 1 2 0) = ⟨⟨2,2,some ⟨program,[]⟩⟩,.held,0⟩ ∧
    dispatch start 2 (.resume 1 9) = ⟨⟨2,9,none⟩,.commit answer,2⟩ := by decide

-- Same final answer, different first stack. The receiver accepts both Raws.
def other : Raw := .add (.litInt 1) (.litInt 2)
def competition : KernelState :=
  {image 9 first with maxProcesses := 2, ready :=
    [{proc 9 ⟨[.pushInt 7],[]⟩ with pid := 2},proc 9 first]}

theorem limits :
    sessionRunRaw 1 1 3 other =
      some (image 9 ⟨[.pushInt 2,.add],[.int 1]⟩,1) ∧
    sessionRunRaw 1 3 3 other = some (finalSt,3) ∧
    restoredRun competition =
      some ({competition with ready := [proc 9 first],finished := [(2,[.int 7])]},1) ∧
    ready 9 ⟨[],answer⟩ = true ∧
    (bootSession {image 9 first with capacity := 2}) = none ∧
    (bootSession (image 9 first)).map (runBootSession 1 1 1) =
      some (image 9 second,1) ∧
    (bootSession (image 9 second)).map (runBootSession 1 1 1) =
      some (finalSt,1) := by
  repeat' first | constructor | rfl

#print axioms boundaries
#print axioms contrasts
#print axioms policy
#print axioms limits
end CompletionReserve.TickBridge

namespace CompletionReserve.Reentry
open AxiomLang AxiomVM AxiomVM.Kernel TickBridge
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

-- A window is (quantum, ticks). Refill is a comparison policy only.
abbrev Plan := List (Nat × Nat)
def next (refill : Bool) (f u : Nat) := if refill then f else f-u

def series (refill : Bool) : Plan → Nat → KernelState → KernelState × Nat
  | [], _, st => (st,0)
  | (q,n)::ws, f, st =>
    let x := runBudget q n f st
    let y := series refill ws (next refill f x.2) x.1
    (y.1,x.2+y.2)

def checked (refill : Bool) : Plan → Nat → KernelState → Option (KernelState × Nat)
  | [], _, st => some (st,0)
  | (q,n)::ws, f, st => do
    let bs ← bootSession st
    let x := runBootSession q n f bs
    let y ← checked refill ws (next refill f x.2) x.1
    return (y.1,x.2+y.2)

theorem rescan {st : KernelState} (h : Restored bootCfg st) :
    restoreCheck bootCfg st = true := by
  obtain ⟨⟨⟨a,b,c,d⟩,e,g⟩,wire,hist,ch,cap,m⟩ := h
  simp only [restoreCheck, restoreCheckBase, checkBoot, Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨a,b,c,?_,e,g⟩,hist⟩,?_⟩,m.symm ▸ ch⟩,cap⟩,m⟩
  · rintro ⟨k,l⟩ hl
    simpa only [queueOf_eq_of_mem b hl] using d k
  · rintro ⟨k,l⟩ hl v hv
    exact wire k v (by rw [queueOf_eq_of_mem b hl]; exact hv)

theorem bridge (r : Bool) (ws : Plan) (f : Nat) (st : KernelState)
    (h : Restored bootCfg st) :
    checked r ws f st = some (series r ws f st) := by
  induction ws generalizing st f with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨q,n⟩ := w
    simp [checked,bootSession,rescan h,
      runBootSession,runRestored,series]
    rw [ih _ _ (restored_runBudget q n f h)]
    rfl

-- Total VM debit, including traps, for arbitrary queues.
theorem ledger (ws : Plan) (f : Nat) (st : KernelState) :
    (series false ws f st).2 ≤ f := by
  induction ws generalizing f st with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    obtain ⟨q,n⟩ := w
    have a := runBudget_spent_le_budget q n f st
    have b := ih (f-(runBudget q n f st).2) (runBudget q n f st).1
    simp only [series,next,Bool.false_eq_true,ite_false]
    omega

def LiveRun (st goal : KernelState) (v : List Value) (l : Nat) : Prop :=
  ∃ p, st.ready = [p] ∧ 0 < l ∧ p.code.length = l ∧
    execPartial p.maxStack p.env p.code.length p.code p.stack = .done v p.code.length ∧
    finishState st p.pid v = goal

-- Only the unfinished branch is new. Keep the exact eventual state.
theorem short (q n f l : Nat) (st goal : KernelState) (v : List Value)
    (h : LiveRun st goal v l) (small : min f (n*q) < l) :
    (runBudget q n f st).2 = min f (n*q) ∧
    LiveRun (runBudget q n f st).1 goal v (l-min f (n*q)) := by
  induction n generalizing st f l with
  | zero => simpa [runBudget] using h
  | succ n ih =>
    cases f with
    | zero => simpa [runBudget] using h
    | succ f =>
      obtain ⟨p,one,pos,rfl,ok,rfl⟩ := h
      rw [Nat.succ_mul] at small ⊢
      rcases cut _ _ _ _ _ ok (min q (f+1)) with ⟨_,_⟩ | ⟨lt,r,t,d,m,g⟩
      · omega
      let st' := {st with ready := [{p with code := r, stack := t}]}
      have a : LiveRun st' (finishState st p.pid v) v r.length :=
        ⟨{p with code := r, stack := t},rfl,by omega,rfl,g,rfl⟩
      have b := ih (f+1-min q (f+1)) _ _ a (by omega)
      simp only [runBudget,tick,tickUsed,one,d,Partial.used,List.nil_append]
      rw [b.1,show p.code.length - min (f+1) (n*q+q) =
        r.length - min (f+1-min q (f+1)) (n*q) by omega]
      exact ⟨by omega,b.2⟩

def capacity (r : Bool) (f : Nat) (ws : Plan) :=
  if r then (ws.map fun w => min f (w.2*w.1)).sum
  else min f (ws.map fun w => w.2*w.1).sum

theorem emptyQueue (r : Bool) (ws : Plan) (f : Nat) (st : KernelState)
    (h : st.ready = []) : series r ws f st = (st,0) := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨q,n⟩ := w
    simp [series,idle q n f st h,ih]

theorem progress (r : Bool) (ws : Plan) (f l : Nat) (st goal : KernelState)
    (v : List Value) (h : LiveRun st goal v l) :
    (series r ws f st).2 = min l (capacity r f ws) ∧
    ((series r ws f st).1 = goal ↔ l ≤ capacity r f ws) := by
  induction ws generalizing st f l with
  | nil =>
    obtain ⟨p,one,pos,_,_,rfl⟩ := h
    have ne : st ≠ finishState st p.pid v := by
      intro eq
      have z := congrArg KernelState.ready eq
      rw [one] at z
      cases z
    cases r <;> simp [series,capacity,ne,Nat.ne_of_gt pos]
  | cons w ws ih =>
    obtain ⟨q,n⟩ := w
    by_cases s : min f (n*q) < l
    · obtain ⟨u,a⟩ := short q n f l st goal v h s
      have b := ih (next r f (min f (n*q))) _ _ a
      simp only [series,u,b.1,b.2]
      cases r <;> simp [capacity,next] <;> omega
    · obtain ⟨p,one,pos,rfl,ok,rfl⟩ := h
      have d := (exactWindow _ _ _ one pos ok q n f).mpr (by omega)
      simp only [series,d,emptyQueue r ws _ (finishState st p.pid v) rfl]
      cases r <;> simp [capacity] <;> omega

#print axioms progress
#print axioms bridge
#print axioms ledger

-- Replace only the live final dispatch of scheduled. Its fuel is t.left.
theorem liveTicket (s : Slot) (f n : Nat) (rs : List Request)
    (valid0 : valid s) (fund : need s ≤ f)
    (t : Total) (ht : t = run s f n rs) (h : Held) (held : t.s.h = some h)
    (pos : 0 < h.rest.length) (st : KernelState) (restored : Restored bootCfg st)
    (p : Process) (one : st.ready = [p]) (code : p.code = h.rest)
    (env : p.env = []) (stack : p.stack = h.stack) (bound : p.maxStack = t.s.b)
    (ws : Plan) :
    dispatch t.s t.left (.resume t.s.g t.s.b) =
      ⟨⟨t.s.g+1,t.s.b,none⟩,.commit answer,h.rest.length⟩ ∧
    (checked false ws t.left st = some (finishState st p.pid answer,h.rest.length) ↔
      h.rest.length ≤ (ws.map fun w => w.2*w.1).sum) := by
  subst t
  refine ⟨(finalTicket s f n rs valid0 fund).2 h held,?_⟩
  have z := sequence s f n rs valid0 fund
  have paid := z.2.2.2.2.2.1
  simp [need,held] at paid
  have good := z.2.2.2.2.1 h held
  unfold ready resumeVM at good
  have a : LiveRun st (finishState st p.pid answer) answer h.rest.length := by
    refine ⟨p,one,pos,by rw [code],?_,rfl⟩
    rw [code,env,stack,bound]
    cases d : execPartial (run s f n rs).s.b [] h.rest.length h.rest h.stack <;>
      simp [d] at good
    simp [good]
  have b := progress false ws (run s f n rs).left _ _ _ _ a
  rw [bridge _ _ _ _ restored,Option.some.injEq,Prod.ext_iff,b.1,b.2]
  simp [capacity]
  omega

def demo (r : Bool) (initialFuel : Nat) (ws : Plan) := do
  let (st,u) ← sessionRunRaw 1 1 initialFuel input
  checked r ws (initialFuel-u) st

def two : Plan := [(1,1),(2,3)]
def bad : KernelState := image 2 ⟨[.pushInt 3,.add,.add],[.int 0]⟩

theorem examples :
    demo false 2 two = some (image 9 second,1) ∧
    demo true 2 two = some (finalSt,2) ∧
    demo false 3 two = some (finalSt,2) ∧
    demo false 3 [(0,8),(4,0)] = some (image 9 first,0) ∧
    demo false 3 [] = some (image 9 first,0) ∧
    demo false 1 two = some (image 9 first,0) ∧
    demo false 9 [(4,3),(1,1)] = some (finalSt,2) ∧
    checked false [(1,2),(3,1),(1,1)] 5 bad =
      some ({bad with ready := [], trapped := [(1,.stackUnderflow)]},3) ∧
    checked false two 2 (image 0 first) = none ∧
    checked false [(2,1)] 2 (image 9 first) = some (finalSt,2) ∧
    sessionRunRaw 2 1 2 input = some (image 9 second,2) ∧
    sessionRunRaw 2 1 2 (.litBool true) = none := by
  repeat' first | constructor | rfl

#print axioms liveTicket
#print axioms examples
end CompletionReserve.Reentry

namespace CompletionReserve.FailureBudget
open AxiomVM AxiomVM.Kernel
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

-- The comparison cap also gates the dedicated resume. Its stamp cannot
-- be silently changed. Ordinary tickets are separate from this capability.
structure Policy where
  full : Bool
  shrink : Bool
  deriving Repr

structure Bank where
  slot : Slot
  fuel : Nat
  cap : Nat
  deriving Repr, DecidableEq

def Safe (x : Bank) :=
  valid x.slot ∧ need x.slot ≤ x.fuel ∧ x.slot.b ≤ x.cap

def finish (x : Bank) :=
  if x.slot.b ≤ x.cap then dispatch x.slot x.fuel (.resume x.slot.g x.slot.b)
  else deny x.slot

theorem exactResume (s : Slot) (h : Held) (f c : Nat)
    (v : valid s) (z : s.h = some h) :
    (finish ⟨s,f,c⟩).e = .commit answer ↔ s.b ≤ c ∧ need s ≤ f := by
  obtain ⟨fit,ok⟩ := canFinish s h v z
  simp [finish,dispatch,z,fit,ok,need,deny]
  split
  · split <;> simp <;> omega
  · simp; omega

-- A failure leaves the entire slot intact. This also covers zero charge.
theorem failureIff (s : Slot) (h : Held) (f c fee : Nat)
    (v : valid s) (z : s.h = some h) (paid : fee ≤ f) :
    (finish ⟨s,f-fee,c⟩).e = .commit answer ↔
      s.b ≤ c ∧ fee + need s ≤ f := by
  rw [exactResume s h _ _ v z]
  omega

def failed : Event → Bool
  | .trap _ | .unfit => true
  | _ => false

def fee (p : Policy) (q : Nat) (o : Out) :=
  if p.full && failed o.e then q else o.u

def capAfter (p : Policy) (c b : Nat) (o : Out) :=
  if failed o.e && !p.shrink then c else b

-- The extra charge is withheld before calling the existing funded rule.
def extra (p : Policy) (b q : Nat) :=
  if p.full && (forecast b q).2.isNone then q - (forecast b q).1 else 0

def permits (p : Policy) (s : Slot) (b q : Nat) : Prop :=
  (p.shrink && (forecast b q).2.isNone) = true → s.b ≤ b
instance (p : Policy) (s : Slot) (b q : Nat) : Decidable (permits p s b q) := by
  unfold permits
  infer_instance

theorem prediction (p : Policy) (s : Slot) (c b q : Nat)
    (hc : s.b ≤ c) (hb : b < 10) (hq : q < 4) :
    let o := attempt s b q
    fee p q o = o.u + extra p b q ∧
    reserve s b q = o.u + need o.s ∧
    (permits p s b q ↔ o.s.b ≤ capAfter p c b o) := by
  have a : check b q = true := certificate ⟨b,hb⟩ ⟨q,hq⟩
  have le : (forecast b q).1 ≤ q := by unfold forecast; split <;> simp [Nat.min_le_left]
  unfold check at a
  unfold attempt reserve extra permits
  cases d : forecast b q with
  | mk u k =>
    simp only [d,Bool.and_eq_true,decide_eq_true_eq] at a le
    obtain ⟨hu,h⟩ := a
    dsimp only
    rw [hu]
    cases z : post b (execPartial b [] q program []) with
    | keep e =>
      cases e <;> simp [z] at h
      all_goals
        subst k
        cases p with
        | mk full shrink =>
          cases full <;> cases shrink <;>
            simp [fee,failed,publish,capAfter,hc,Nat.add_sub_of_le le]
    | replace t =>
      simp [z] at h
      simp [h.1,fee,failed,publish,capAfter,need]
    | finish w =>
      simp [z] at h
      simp [h.1,fee,failed,publish,capAfter,need]

inductive Reason where
  | invalid | wide | budget | authority | reserveLow | vm (e : Event)
  deriving DecidableEq, Repr

structure Result where
  next : Bank
  why : Reason
  used : Nat
  charge : Nat
  deriving DecidableEq, Repr

def refuse (x : Bank) (w : Reason) : Result := ⟨x,w,0,0⟩

-- Retry stream with one trusted final resume. The code is fixed to program.
structure Ask where
  gen : Nat
  bound : Nat
  quantum : Nat
  deriving Repr

def step (guarded : Bool) (p : Policy) (x : Bank) (r : Ask) : Result :=
  let s := x.slot
  let b := r.bound
  let q := r.quantum
  if r.gen ≠ s.g ∨ live s ≠ 1 then refuse x .invalid
  else if b > x.cap ∨ b > s.b ∨ b ≥ 10 then refuse x .wide
  else if q > x.fuel ∨ q ≥ 4 then refuse x .budget
  else if guarded ∧ ¬ permits p s b q then refuse x .authority
  else if guarded ∧ reserve s b q + extra p b q > x.fuel then refuse x .reserveLow
  else
    let o := attempt s b q
    let cost := fee p q o
    ⟨⟨o.s,x.fuel-cost,capAfter p x.cap b o⟩,.vm o.e,o.u,cost⟩

def winOf : Reason → Nat
  | .vm e => win e
  | _ => 0

def Sound (x : Bank) (y : Result) :=
  Safe y.next ∧ y.next.fuel + y.charge = x.fuel ∧ y.used ≤ y.charge ∧
  y.next.cap ≤ x.cap ∧ y.next.slot.b ≤ x.slot.b ∧
  winOf y.why + live y.next.slot = live x.slot

theorem one (p : Policy) (x : Bank) (r : Ask) (ok : Safe x) :
    Sound x (step true p x r) := by
  have d (w : Reason) (h : winOf w = 0) : Sound x (refuse x w) := by
    simp [Sound,refuse,ok,h]
  simp only [step,true_and]
  split
  · exact d _ rfl
  split
  · exact d _ rfl
  split
  · exact d _ rfl
  split
  · exact d _ rfl
  split
  · exact d _ rfl
  rename_i a b q auth pay
  obtain ⟨v,_,hc⟩ := ok
  obtain ⟨feeEq,resEq,capEq⟩ :=
    prediction p x.slot x.cap r.bound r.quantum hc (by omega) (by omega)
  have hv := capEq.mp (by exact Classical.byContradiction auth)
  obtain ⟨val,_,bound,count,_⟩ := funded x.slot x.fuel r.bound r.quantum v
    (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [Sound,Safe,winOf]
  refine ⟨⟨val,by omega,hv⟩,by omega,by omega,?_,bound,count⟩
  unfold capAfter
  split <;> omega

def stream (guarded : Bool) (p : Policy) (x : Bank) : List Ask → List Result × Bank
  | [] => ([],x)
  | r::rs =>
    let y := step guarded p x r
    let t := stream guarded p y.next rs
    (y::t.1,t.2)

theorem ledger (p : Policy) (x : Bank) (rs : List Ask) (ok : Safe x) :
    let (log,t) := stream true p x rs
    log.length = rs.length ∧ t.fuel + (log.map Result.charge).sum = x.fuel ∧
    (log.map Result.used).sum ≤ (log.map Result.charge).sum ∧
    t.cap ≤ x.cap ∧ t.slot.b ≤ x.slot.b ∧
    (log.map (fun y => winOf y.why)).sum + live t.slot = live x.slot ∧ Safe t := by
  induction rs generalizing x with
  | nil => simp [stream,ok]
  | cons r rs ih =>
    obtain ⟨k,a,b,c,d,e⟩ := one p x r ok
    obtain ⟨l,u,v,w,z,g,h⟩ := ih _ k
    simp only [stream,List.length_cons,List.map_cons,List.sum_cons]
    exact ⟨by rw [l],by omega,by omega,by omega,by omega,by omega,h⟩

theorem completion (p : Policy) (x : Bank) (rs : List Ask) (ok : Safe x) :
    let t := (stream true p x rs).2
    ∀ h, t.slot.h = some h → (finish t).e = .commit answer := by
  obtain ⟨_,_,_,_,_,_,v,f,c⟩ := ledger p x rs ok
  dsimp only
  intro h z
  exact (exactResume _ h _ _ v z).mpr ⟨c,f⟩

-- Conditional product bridge. The caller supplies the exact singleton state.
open TickBridge
theorem window (p : Policy) (x : Bank) (rs : List Ask) (ok : Safe x)
    (t : Bank) (eq : (stream true p x rs).2 = t)
    (h : Held) (z : t.slot.h = some h) (st : KernelState) (proc : Process)
    (single : st.ready = [proc]) (code : proc.code = h.rest)
    (stack : proc.stack = h.stack) (env : proc.env = [])
    (stamp : proc.maxStack = t.slot.b) (pos : 0 < proc.code.length) (q n : Nat) :
    (finish t).e = .commit answer ∧
    (runBudget q n t.fuel st = (finishState st proc.pid answer,proc.code.length) ↔
      proc.code.length ≤ n*q) := by
  subst t
  obtain ⟨_,_,_,_,_,_,v,f,c⟩ := ledger p x rs ok
  have a := v h z
  unfold ready resumeVM at a
  have good : execPartial proc.maxStack proc.env proc.code.length proc.code proc.stack =
      .done answer proc.code.length := by
    rw [code,stack,env,stamp]
    cases d : execPartial (stream true p x rs).2.slot.b [] h.rest.length h.rest h.stack <;>
      simp [d] at a
    simp [a]
  simp [need,z] at f
  exact ⟨completion p x rs ok h z,
    (exactWindow _ _ _ single pos good q n _).trans
      (and_iff_right (by rw [code]; exact f))⟩

def bank (f : Nat) : Bank := ⟨start,f,9⟩
theorem initialSafe (f : Nat) (hf : 2 ≤ f) : Safe (bank f) :=
  ⟨initial.1,initial.2.symm ▸ hf,Nat.le_refl 9⟩

def act : Policy := ⟨false,false⟩
def flat : Policy := ⟨true,false⟩
def lower : Policy := ⟨false,true⟩
def ask (b q : Nat) : Ask := ⟨1,b,q⟩
def retry (g : Bool) (p : Policy) (f b q : Nat) :=
  step g p (bank f) (ask b q)

-- Search in lexicographic order of fuel, quantum, then bound.
def losses (p : Policy) (g : Bool) :=
  [2,3,4,5].flatMap fun f => [0,1,2,3].flatMap fun q =>
    ([0,1,2,3,4,5,6,7,8,9].filter fun b =>
      let y := retry g p f b q
      decide (y.next.slot = start ∧ (finish y.next).e ≠ .commit answer)).map
        fun b => (f,q,b)

theorem minima :
    (losses act false).head? = some (2,1,0) ∧
    (losses lower false).head? = some (2,0,0) ∧
    retry false act 2 0 1 = ⟨bank 1,.vm (.trap .stackOverflow),1,1⟩ ∧
    retry false lower 2 0 0 = ⟨⟨start,2,0⟩,.vm .unfit,0,0⟩ ∧
    (finish (bank 2)).e = .commit answer ∧
    retry false act 2 1 1 = ⟨bank 1,.vm .unfit,1,1⟩ := by decide

def twice (guarded : Bool) :=
  stream guarded act (bank 3) [ask 0 1,ask 0 1]

theorem contrasts :
    retry false act 3 0 2 = ⟨bank 2,.vm (.trap .stackOverflow),1,1⟩ ∧
    retry false flat 3 0 2 = ⟨bank 1,.vm (.trap .stackOverflow),1,2⟩ ∧
    retry true flat 3 0 2 = refuse (bank 3) .reserveLow ∧
    retry true act 3 0 2 = retry false act 3 0 2 ∧
    retry true lower 3 0 2 = refuse (bank 3) .authority ∧
    retry true act 2 1 3 = refuse (bank 2) .budget ∧
    retry true act 2 2 0 = refuse (bank 2) .reserveLow ∧
    need (retry false act 2 2 0).next.slot = 3 ∧
    (finish (retry false act 2 2 0).next).e = .deny ∧
    (twice false).2 = bank 1 ∧ (twice true).2 = bank 2 ∧
    (finish (twice true).2).e = .commit answer ∧
    (step true act (bank 3) ⟨0,2,1⟩).why = .invalid ∧
    (retry true act 3 10 1).why = .wide ∧
    (stream true flat (bank 3) [ask 2 3,⟨2,2,0⟩]).1.map Result.why =
      [.vm (.commit answer),.invalid] := by decide

-- Exact inside the certificate domain, after generation, bound and q checks.
theorem admission (p : Policy) (s : Slot) (c b q f : Nat)
    (hc : s.b ≤ c) (hb : b < 10) (hq : q < 4) :
    let o := attempt s b q
    (permits p s b q ∧ reserve s b q + extra p b q ≤ f) ↔
      o.s.b ≤ capAfter p c b o ∧ fee p q o + need o.s ≤ f := by
  obtain ⟨a,d,e⟩ := prediction p s c b q hc hb hq
  dsimp only
  rw [e,d,a,Nat.add_right_comm]

theorem actualLedger (shrink : Bool) (x : Bank) (rs : List Ask) (ok : Safe x) :
    let (log,t) := stream true ⟨false,shrink⟩ x rs
    t.fuel + (log.map Result.used).sum = x.fuel := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,a,_⟩ := one ⟨false,shrink⟩ x r ok
    have h := ih _ k
    have e : (step true ⟨false,shrink⟩ x r).charge =
        (step true ⟨false,shrink⟩ x r).used := by
      simp only [step]
      repeat' first | split | rfl
    simp only [stream,List.map_cons,List.sum_cons]
    dsimp only at h
    omega

#print axioms exactResume
#print axioms admission
#print axioms actualLedger
#print axioms failureIff
#print axioms prediction
#print axioms one
#print axioms ledger
#print axioms completion
#print axioms window
#print axioms initialSafe
#print axioms minima
#print axioms contrasts
end CompletionReserve.FailureBudget
