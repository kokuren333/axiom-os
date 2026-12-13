import Std

/- Independent integer push/add model. Only executed requests spend a slot.
   A trusted fresh grant is explicit. Resume consumes the entire suffix.
   Guest instruction fees exclude history lookup and host work. -/
namespace ReholdHistoryAgreement

abbrev Code := List (Option Int)
abbrev Stack := List Int

def op : Option Int → Stack → Option Stack
  | some x, s => some (x :: s)
  | none, b :: a :: s => some ((a+b) :: s)
  | _, _ => none

inductive R where
  | ok (s : Stack) (ds : List Nat)
  | fail (i : Nat)
  deriving DecidableEq

def run (b : Nat) : Code → Stack → Nat → R
  | [], s, _ => .ok s []
  | x::xs, s, i =>
    match op x s with
    | none => .fail (i+1)
    | some t =>
      if t.length ≤ b then
        match run b xs t (i+1) with
        | .fail j => .fail j
        | .ok u d => .ok u (t.length::d)
      else .fail (i+1)

def hit (b : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | d::ds, i => if d ≤ b then hit b ds (i+1) else some (i+1)

-- The query may extend past the recorded prefix.
theorem replay (B b : Nat) (c : Code) (s u : Stack) (i j q k : Nat)
    (d : List Nat) (h : run B (c.take k) s i = .ok u d)
    (e : hit b (d.take q) i = some j) :
    run b (c.take q) s i = .fail j := by
  induction c generalizing s i q k d with
  | nil => simp [run] at h; simp [h.2,hit] at e
  | cons x xs ih =>
    cases q with
    | zero => simp [hit] at e
    | succ q =>
      cases k with
      | zero => simp [run] at h; simp [h.2,hit] at e
      | succ k =>
        simp only [List.take_succ_cons,run] at h
        split at h
        · contradiction
        next t ht =>
          split at h
          · cases hr : run B (xs.take k) t (i+1) with
            | fail => simp [hr] at h
            | ok v ds =>
              simp [hr] at h
              rcases h with ⟨rfl,rfl⟩
              by_cases a : t.length ≤ b
              · simp [hit,a] at e
                simp [run,ht,a,ih t (i+1) q k ds hr e]
              · simp [hit,a] at e
                simp [run,ht,a,e]
          · contradiction

structure Slot where
  held : Option (Stack × List Nat)
  gen : Nat
  cap : Nat
  done : Nat := 0
  fuel : Nat := 0
  deriving DecidableEq

abbrev State := Slot × Nat × Nat

inductive Req where
  | hold (fresh : Bool) (code : Code) (b q : Nat)
  | resume (g b : Nat)

def fee (settle : Bool) (q j : Nat) := if settle then j else q
def pay (s : Slot) (m n k : Nat) : State := (s,m-k,n-1)

def tick (c : Code) (settle : Bool) (z : State) (r : Req) : State :=
  let (s,m,n) := z
  if n = 0 then z else
  match r with
  | .hold fresh a b q =>
    if a = c ∧ q ≤ m ∧
        (if fresh then s.held = none
         else s.held ≠ none ∧ b ≤ s.cap) then
      match run b (c.take q) [] 0 with
      | .fail j => pay s m n (fee settle q j)
      | .ok t ds =>
        if q < c.length then
          pay {s with held := some (t,ds),
                      gen := s.gen+1, cap := b} m n q
        else pay s m n (fee settle q c.length)
    else z
  | .resume g b =>
    match s.held with
    | none => z
    | some (t,ds) =>
      let tail := c.drop ds.length
      if g = s.gen ∧ b = s.cap ∧ t.length ≤ b ∧ tail.length ≤ m then
        match run b tail t 0 with
        | .fail _ => z
        | .ok _ _ =>
          pay {s with held := none, done := s.done+1,
                      fuel := s.fuel+c.length} m n tail.length
      else z

def re (c : Code) (b q : Nat) := Req.hold false c b q

section
variable {c : Code} {s : Slot} {m n b q j : Nat}
         {t : Stack} {d : List Nat}

def ValidHit (c : Code) (s : Slot) (m b q j : Nat)
    (t : Stack) (d : List Nat) :=
  s.held = some (t,d) ∧ b ≤ s.cap ∧ q ≤ m ∧
  run s.cap (c.take d.length) [] 0 = .ok t d ∧
  hit b (d.take q) 0 = some j

theorem failed (p : Bool) (h : ValidHit c s m b q j t d) (n : Nat) :
    tick c p (s,m,n+1) (re c b q) =
      pay s m (n+1) (fee p q j) := by
  obtain ⟨a,l,k,v,e⟩ := h
  have w := replay _ _ _ _ _ _ _ _ _ _ v e
  simp [tick,re,a,l,k,w]

theorem preserved (p : Bool) (h : ValidHit c s m b q j t d) (n : Nat) :
    (tick c p (s,m,n+1) (re c b q)).1 = s := by
  rw [failed p h]
  rfl

theorem charged (p : Bool) (h : ValidHit c s m b q j t d) (n : Nat) :
    (tick c p (s,m,n+1) (re c b q)).2 = (m-fee p q j,n) := by
  rw [failed p h]
  rfl

theorem retry (p : Bool) (h : ValidHit c s m b q j t d)
    (n k : Nat) (len : k < c.length) {v : Stack} {ds : List Nat}
    (ok : run s.cap (c.take k) [] 0 = .ok v ds) :
    (tick c p (tick c p (s,m,n+2) (re c b q))
      (re c s.cap k)).1.gen = s.gen+1 ↔
      k ≤ m-fee p q j := by
  rw [failed p h]
  by_cases a : k ≤ m-fee p q j <;>
    simp [tick,pay,re,h.1,ok,len,a]

end

def many (c : Code) (p : Bool) := List.foldl (tick c p)

theorem mono (c : Code) (p : Bool) (z : State) (rs : List Req) :
    (many c p z rs).2.1 ≤ z.2.1 ∧
    (many c p z rs).2.2 ≤ z.2.2 := by
  induction rs generalizing z with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons r rs ih =>
    have a := ih (tick c p z r)
    have l : (tick c p z r).2.1 ≤ z.2.1 ∧
        (tick c p z r).2.2 ≤ z.2.2 := by
      rcases z with ⟨s,m,n⟩
      simp only [tick]
      repeat' first
        | split
        | exact ⟨Nat.le_refl _,Nat.le_refl _⟩
        | exact ⟨Nat.sub_le _ _,Nat.sub_le _ _⟩
    exact ⟨Nat.le_trans a.1 l.1,Nat.le_trans a.2 l.2⟩

theorem frozen (c : Code) (p : Bool)
    (s : Slot) (m : Nat) (rs : List Req) :
    many c p (s,m,0) rs = (s,m,0) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih

def Sound (c : Code) (s : Slot) : Prop :=
  ∀ t d, s.held = some (t,d) →
    run s.cap (c.take d.length) [] 0 = .ok t d

theorem sizeOK (b : Nat) (c : Code) (t u : Stack)
    (i : Nat) (d : List Nat)
    (h : run b c t i = .ok u d) : d.length = c.length := by
  induction c generalizing t i d with
  | nil => simp [run] at h; simp [h.2]
  | cons x xs ih =>
    simp only [run] at h
    split at h
    · contradiction
    next v hv =>
      split at h
      · cases hr : run b xs v (i+1) with
        | fail => simp [hr] at h
        | ok w ds =>
          simp [hr] at h
          rcases h with ⟨rfl,rfl⟩
          simp [ih v _ ds hr]
      · contradiction

theorem keep (c : Code) (p : Bool) (z : State)
    (r : Req) (h : Sound c z.1) :
    Sound c (tick c p z r).1 := by
  rcases z with ⟨s,m,n⟩
  simp only [tick]
  repeat' first | exact h | split | simp only [pay]
  all_goals
    intro t d e
    simp at e
    try
      rcases e with ⟨rfl,rfl⟩
      rename_i hr lt
      have l := sizeOK _ _ _ _ _ _ hr
      simp [l,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt),hr]

theorem soundMany (c : Code) (p : Bool)
    (z : State) (rs : List Req) (h : Sound c z.1) :
    Sound c (many c p z rs).1 := by
  induction rs generalizing z with
  | nil => exact h
  | cons r rs ih => exact ih _ (keep c p z r h)

def fast (c : Code) (p : Bool) (z : State) (r : Req) : State :=
  match z,r with
  | (s,m,n+1), .hold false a b q =>
    match s.held with
    | some (_,d) =>
      if a = c ∧ b ≤ s.cap ∧ q ≤ m then
        match hit b (d.take q) 0 with
        | some j => pay s m (n+1) (fee p q j)
        | none => tick c p z r
      else tick c p z r
    | none => tick c p z r
  | _,_ => tick c p z r

theorem same (c : Code) (p : Bool) (z : State)
    (r : Req) (h : Sound c z.1) :
    fast c p z r = tick c p z r := by
  unfold fast
  repeat' first | rfl | split
  rename_i s m n a b q _ t d hs g _ j hj
  obtain ⟨rfl,l,k⟩ := g
  exact (failed p
    (show ValidHit a s m b q j t d from ⟨hs,l,k,h t d hs,hj⟩)
    n).symm

theorem agreement (c : Code) (p : Bool)
    (z : State) (rs : List Req) (h : Sound c z.1) :
    rs.foldl (fast c p) z = many c p z rs := by
  induction rs generalizing z with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,same c p z r h]
    exact ih _ (keep c p z r h)

theorem hitBound (b i j : Nat) (d : List Nat)
    (h : hit b d i = some j) :
    i < j ∧ j ≤ i + d.length := by
  induction d generalizing i with
  | nil => simp [hit] at h
  | cons x xs ih =>
    simp only [hit] at h
    simp only [List.length_cons]
    split at h
    · have a := ih _ h; omega
    · simp at h; omega

theorem exactFee (b q j m : Nat) (d : List Nat) (p : Bool)
    (h : hit b (d.take q) 0 = some j) (k : q ≤ m) :
    m - fee p q j + fee p q j = m := by
  have a := hitBound _ _ _ _ h
  rw [List.length_take] at a
  cases p <;> simp [fee] <;> omega

def A : Code := [some 1,some 2,some 0,none,none,some 4,none]
def B : Code := [some 1,some 2,none,some 0,some 4,none,none]
def start (c : Code) :=
  tick c false (⟨none,0,0,0,0⟩,15,3) (.hold true c 3 6)
def pair (c : Code) (p : Bool) :=
  many c p (start c) [re c 2 5,re c 3 6]

theorem casesAB :
    start A = (⟨some ([4,3],[1,2,3,2,1,2]),1,3,0,0⟩,9,2) ∧
    start B = (⟨some ([4,3],[1,2,1,2,3,2]),1,3,0,0⟩,9,2) ∧
    ValidHit A (start A).1 9 2 5 3 [4,3] [1,2,3,2,1,2] ∧
    ValidHit B (start B).1 9 2 5 5 [4,3] [1,2,1,2,3,2] ∧
    pair A false = ((start A).1,4,1) ∧
    pair B false = ((start B).1,4,1) ∧
    pair A true = ({(start A).1 with gen := 2},0,0) ∧
    pair B true = ((start B).1,4,1) := by
  unfold ValidHit
  decide

def mix : List Req :=
  [re A 3 2,re A 3 6,.resume 3 3,.hold true A 4 1]
def base : State := ((start A).1,10,4)
def C : Code := [some 1,some 2,none]
def small (p : Bool) :=
  let z := tick C p (⟨none,0,0,0,0⟩,6,3) (.hold true C 2 2)
  many C p z [re C 1 3,re C 2 2]

-- Negative controls: charge peak 3 or commit the failed bound 2.
def badPeak (c : Code) :=
  tick c true (pay (start c).1 9 2 3) (re c 3 6)
def badStamp :=
  tick A true (pay {(start A).1 with cap := 2} 9 2 3) (re A 3 6)

theorem checks :
    many A true base mix = (⟨some ([1],[1]),4,4,1,7⟩,0,0) ∧
    many A false base mix = many A true base mix ∧
    many A true base [re B 3 6,re A 4 1,.resume 0 3,
      .resume 1 2,.hold true A 4 1] = base ∧
    tick A true (pair A true) (.resume 2 3) = pair A true ∧
    (small false).1.gen = 1 ∧ (small true).1.gen = 2 ∧
    (badPeak B).1.gen = 2 ∧ (pair B true).1.gen = 1 ∧
    badStamp.1.gen = 1 ∧ (pair A true).1.gen = 2 ∧
    run 3 A [] 0 = .ok [7] [1,2,3,2,1,2,1] ∧
    run 3 B [] 0 = .ok [7] [1,2,1,2,3,2,1] := by decide

-- Exchanging the histories breaks the precondition of agreement.
def swapped : State := ((start B).1,9,2)
theorem historyMatters :
    ¬ Sound A swapped.1 ∧
    (fast A true swapped (re A 2 5)).2 = (4,1) ∧
    (tick A true swapped (re A 2 5)).2 = (6,1) := by
  constructor
  · intro h
    have e := h [4,3] [1,2,1,2,3,2] rfl
    exact (by decide : run 3 (A.take 6) [] 0 ≠
      .ok [4,3] [1,2,1,2,3,2]) e
  · decide

end ReholdHistoryAgreement
