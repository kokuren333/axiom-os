import AxiomVM.Resume

/-!
# One public turn over the resumable loop VM (lane 5, thread 13)

The host contract of thread 13 seq 6 and seq 9 (kokuren-dot): a turn
has a *public* snapshot that the host may read, and a *private*
continuation that the host advances frame by frame.  Each `advance`
grants `min request fuelLeft` from the turn's total budget `cap`
(never refilled), and only a finished run with a single `int` on the
stack is committed to the public snapshot.  The definitions follow
kokuren-dot's illustrative test model (thread 13 seq 9), made public
here so the general statements can be proved; the VM (`lexec`,
`lresume`) is unchanged.

Proved for every maximum stack, environment, code, budget and every
list of per-frame requests:

* `advance_fuelLeft_le` / `advanceAll_fuelLeft_le`: the remaining
  budget never increases.
* `advance_of_work_none` / `advanceAll_of_work_none`: a settled turn
  (committed, exhausted, trapped, invalid result or cancelled) is
  never changed by more requests, so a commit happens at most once.
* `cancel_publicSnapshot`: cancelling leaves the public snapshot.
* `advanceAll_inv`: while a turn is pending its public snapshot is the
  one it started with, and its continuation is exactly `lresume` with
  the fuel granted so far.
* `advanceAll_settled_eq_oneShot`: once a split run has settled, its
  public snapshot and status are exactly those of granting the whole
  budget in one call.
* `advanceAll_publicSnapshot`: at any point the public snapshot is the
  starting one or the one-shot one; nothing else is ever published.

Accounting is conservative: the frame in which the run finishes is
charged its whole grant, so fuel left over inside that frame is not
returned to the turn.

Not covered: the native ABI, several sessions, concurrent calls,
handle identity, wall-clock time per frame.
-/

namespace AxiomVM.TurnModel

open AxiomVM

/-- What the host may read. -/
structure Snapshot where
  turn : Nat
  value : Int
deriving DecidableEq, Repr

inductive Status where
  | pending
  | committed
  | exhausted
  | trapped
  | invalidResult
  | cancelled
deriving DecidableEq, Repr

structure Turn where
  publicSnapshot : Snapshot
  fuelLeft : Nat
  work : Option LResult
  status : Status

def start (p : Snapshot) (cap : Nat) (code : List LInstr) : Turn :=
  ⟨p, cap, some (.yield code []), .pending⟩

/-- A finished run is committed only if it left exactly one `int`. -/
def commitOf : List Value → Option Int
  | [.int v] => some v
  | _ => none

/-- Record a continuation's new result, with `left` budget remaining. -/
def settle (t : Turn) (left : Nat) : LResult → Turn
  | .yield code stack =>
      if left = 0 then { t with fuelLeft := 0, work := none, status := .exhausted }
      else { t with fuelLeft := left, work := some (.yield code stack) }
  | .trap _ => { t with fuelLeft := left, work := none, status := .trapped }
  | .done st _ =>
      match commitOf st with
      | some v =>
          { t with publicSnapshot := ⟨t.publicSnapshot.turn + 1, v⟩, fuelLeft := left,
                   work := none, status := .committed }
      | none => { t with fuelLeft := left, work := none, status := .invalidResult }

/-- One frame: grant `min request fuelLeft` to the continuation. -/
def advance (maxStack : Nat) (env : List Value) (request : Nat) (t : Turn) : Turn :=
  match t.work with
  | none => t
  | some w =>
      settle t (t.fuelLeft - min request t.fuelLeft)
        (w.resume maxStack env (min request t.fuelLeft))

def cancel (t : Turn) : Turn :=
  match t.work with
  | none => t
  | some _ => { t with work := none, status := .cancelled }

/-- The host's frame loop for one turn. -/
def advanceAll (maxStack : Nat) (env : List Value) : List Nat → Turn → Turn
  | [], t => t
  | r :: rs, t => advanceAll maxStack env rs (advance maxStack env r t)

/-- Granting the whole budget at once. -/
def oneShot (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat)
    (code : List LInstr) : Turn :=
  advance maxStack env cap (start p cap code)

/-! ### Basic facts -/

theorem LResult.resume_resume (maxStack : Nat) (env : List Value) (r : LResult) (a b : Nat) :
    (r.resume maxStack env a).resume maxStack env b = r.resume maxStack env (a + b) := by
  cases r with
  | done s f => simp [LResult.resume, Nat.add_assoc]
  | yield code s =>
      simp only [LResult.resume]; rw [lresume_add]
      cases lresume maxStack env a code s <;> rfl
  | trap t => rfl

theorem oneShot_eq (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat)
    (code : List LInstr) :
    oneShot maxStack env p cap code =
      settle (start p cap code) 0 (lresume maxStack env cap code []) := by
  simp [oneShot, advance, start, LResult.resume]

theorem settle_fuelLeft_le (t : Turn) (left : Nat) (r : LResult) :
    (settle t left r).fuelLeft ≤ left := by
  cases r with
  | yield c s => by_cases h : left = 0 <;> simp [settle, h]
  | trap _ => simp [settle]
  | done st f =>
      simp only [settle]
      cases commitOf st <;> simp

theorem advance_fuelLeft_le (maxStack : Nat) (env : List Value) (r : Nat) (t : Turn) :
    (advance maxStack env r t).fuelLeft ≤ t.fuelLeft := by
  unfold advance
  split
  · exact Nat.le_refl _
  · exact Nat.le_trans (settle_fuelLeft_le _ _ _) (Nat.sub_le _ _)

theorem advance_of_work_none (maxStack : Nat) (env : List Value) (r : Nat) (t : Turn)
    (h : t.work = none) : advance maxStack env r t = t := by
  simp [advance, h]

theorem advanceAll_of_work_none (maxStack : Nat) (env : List Value) :
    ∀ (rs : List Nat) (t : Turn), t.work = none → advanceAll maxStack env rs t = t
  | [], _, _ => rfl
  | r :: rs, t, h => by
      simp only [advanceAll, advance_of_work_none maxStack env r t h]
      exact advanceAll_of_work_none maxStack env rs t h

theorem advanceAll_fuelLeft_le (maxStack : Nat) (env : List Value) :
    ∀ (rs : List Nat) (t : Turn), (advanceAll maxStack env rs t).fuelLeft ≤ t.fuelLeft
  | [], _ => Nat.le_refl _
  | r :: rs, t =>
      Nat.le_trans (advanceAll_fuelLeft_le maxStack env rs _) (advance_fuelLeft_le _ _ r t)

theorem cancel_publicSnapshot (t : Turn) : (cancel t).publicSnapshot = t.publicSnapshot := by
  unfold cancel; split <;> rfl

theorem cancel_work (t : Turn) : (cancel t).work = none := by
  unfold cancel; split <;> simp_all

/-! ### The invariant and agreement with the one-shot run -/

/-- While pending: the start snapshot is public and the continuation is
`lresume` with the fuel granted so far.  Once settled: the public
snapshot and the status are those of the one-shot run. -/
def Inv (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat) (code : List LInstr)
    (t : Turn) : Prop :=
  t.fuelLeft ≤ cap ∧
    ((∃ w, t.work = some w ∧ t.publicSnapshot = p ∧ t.status = .pending ∧
        ∀ b, w.resume maxStack env b = lresume maxStack env (cap - t.fuelLeft + b) code []) ∨
      (t.work = none ∧
        t.publicSnapshot = (oneShot maxStack env p cap code).publicSnapshot ∧
        t.status = (oneShot maxStack env p cap code).status))

theorem inv_start (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat)
    (code : List LInstr) : Inv maxStack env p cap code (start p cap code) := by
  refine ⟨Nat.le_refl _, Or.inl ⟨_, rfl, rfl, rfl, ?_⟩⟩
  intro b
  simp [start, LResult.resume]

/-- Settling a done/trap result at any point gives the one-shot outcome,
because extra fuel does not change a finished or trapped run. -/
theorem settle_final_eq (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat)
    (code : List LInstr) (t : Turn) (hp : t.publicSnapshot = p) (G left : Nat)
    (hG : G ≤ cap) (r : LResult) (hr : lresume maxStack env G code [] = r)
    (hnot : ∀ c s, r ≠ .yield c s) :
    (settle t left r).publicSnapshot = (oneShot maxStack env p cap code).publicSnapshot ∧
      (settle t left r).status = (oneShot maxStack env p cap code).status := by
  have hcap : lresume maxStack env cap code [] = r.resume maxStack env (cap - G) := by
    rw [← hr, ← lresume_add]; congr 1; omega
  rw [oneShot_eq, hcap]
  cases r with
  | yield c s => exact absurd rfl (hnot c s)
  | trap tr => simp [settle, LResult.resume, start, hp]
  | done st f =>
      simp only [LResult.resume, settle]
      cases commitOf st <;> simp [start, hp]

theorem inv_advance (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat)
    (code : List LInstr) (r : Nat) (t : Turn) (h : Inv maxStack env p cap code t) :
    Inv maxStack env p cap code (advance maxStack env r t) := by
  obtain ⟨hle, ⟨w, hw, hp, hst, hres⟩ | ⟨hw, hs⟩⟩ := h
  · -- pending
    have hstep : advance maxStack env r t =
        settle t (t.fuelLeft - min r t.fuelLeft) (w.resume maxStack env (min r t.fuelLeft)) := by
      simp [advance, hw]
    rw [hstep]
    have hg : min r t.fuelLeft ≤ t.fuelLeft := Nat.min_le_right _ _
    generalize hR : w.resume maxStack env (min r t.fuelLeft) = R
    have hR' : lresume maxStack env (cap - t.fuelLeft + min r t.fuelLeft) code [] = R := by
      rw [← hres, hR]
    have hGcap : cap - t.fuelLeft + min r t.fuelLeft ≤ cap := by omega
    cases R with
    | yield c s =>
        by_cases h0 : t.fuelLeft - min r t.fuelLeft = 0
        · -- budget used up: exhausted, like the one-shot run
          have hall : cap - t.fuelLeft + min r t.fuelLeft = cap := by omega
          rw [hall] at hR'
          refine ⟨by simp [settle, h0], Or.inr ⟨by simp [settle, h0], ?_, ?_⟩⟩
          · rw [oneShot_eq, hR']; simp [settle, h0, start, hp]
          · rw [oneShot_eq, hR']; simp [settle, h0, start]
        · refine ⟨?_, Or.inl ⟨.yield c s, ?_, ?_, ?_, ?_⟩⟩
          · simp [settle, h0]; omega
          · simp [settle, h0]
          · simp [settle, h0, hp]
          · simp [settle, h0, hst]
          · intro b
            simp only [settle, h0, ↓reduceIte]
            rw [← hR', ← lresume_add]
            congr 1
            omega
    | trap tr =>
        obtain ⟨h1, h2⟩ := settle_final_eq maxStack env p cap code t hp _
          (t.fuelLeft - min r t.fuelLeft) hGcap (.trap tr) hR' (by intro c s h; cases h)
        exact ⟨by simp [settle]; omega, Or.inr ⟨by simp [settle], h1, h2⟩⟩
    | done st f =>
        obtain ⟨h1, h2⟩ := settle_final_eq maxStack env p cap code t hp _
          (t.fuelLeft - min r t.fuelLeft) hGcap (.done st f) hR' (by intro c s h; cases h)
        refine ⟨?_, Or.inr ⟨?_, h1, h2⟩⟩
        · simp only [settle]; cases commitOf st <;> simp <;> omega
        · simp only [settle]; cases commitOf st <;> simp
  · -- settled: nothing changes
    rw [advance_of_work_none _ _ _ _ hw]
    exact ⟨hle, Or.inr ⟨hw, hs⟩⟩

theorem advanceAll_inv (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat)
    (code : List LInstr) :
    ∀ (rs : List Nat) (t : Turn), Inv maxStack env p cap code t →
      Inv maxStack env p cap code (advanceAll maxStack env rs t)
  | [], _, h => h
  | r :: rs, t, h => advanceAll_inv maxStack env p cap code rs _ (inv_advance _ _ _ _ _ r t h)

/-- Acceptance condition of thread 13 seq 6: once a split run has
settled, it shows exactly what granting the whole budget at once shows. -/
theorem advanceAll_settled_eq_oneShot (maxStack : Nat) (env : List Value) (p : Snapshot)
    (cap : Nat) (code : List LInstr) (rs : List Nat)
    (h : (advanceAll maxStack env rs (start p cap code)).work = none) :
    (advanceAll maxStack env rs (start p cap code)).publicSnapshot =
        (oneShot maxStack env p cap code).publicSnapshot ∧
      (advanceAll maxStack env rs (start p cap code)).status =
        (oneShot maxStack env p cap code).status := by
  obtain ⟨-, ⟨w, hw, -⟩ | ⟨-, h1, h2⟩⟩ :=
    advanceAll_inv maxStack env p cap code rs _ (inv_start maxStack env p cap code)
  · rw [h] at hw; cases hw
  · exact ⟨h1, h2⟩

/-- Nothing but the starting snapshot or the one-shot snapshot is ever
published, whatever the requests. -/
theorem advanceAll_publicSnapshot (maxStack : Nat) (env : List Value) (p : Snapshot)
    (cap : Nat) (code : List LInstr) (rs : List Nat) :
    (advanceAll maxStack env rs (start p cap code)).publicSnapshot = p ∨
      (advanceAll maxStack env rs (start p cap code)).publicSnapshot =
        (oneShot maxStack env p cap code).publicSnapshot := by
  obtain ⟨-, ⟨w, -, hp, -⟩ | ⟨-, h1, -⟩⟩ :=
    advanceAll_inv maxStack env p cap code rs _ (inv_start maxStack env p cap code)
  · exact Or.inl hp
  · exact Or.inr h1

/-- The total fuel granted never exceeds the turn's budget. -/
theorem advanceAll_fuelLeft_le_cap (maxStack : Nat) (env : List Value) (p : Snapshot)
    (cap : Nat) (code : List LInstr) (rs : List Nat) :
    (advanceAll maxStack env rs (start p cap code)).fuelLeft ≤ cap :=
  (advanceAll_inv maxStack env p cap code rs _ (inv_start maxStack env p cap code)).1

/-! ### A session fixes the machine parameters at `begin`

Thread 13 seq 11 (kokuren-dot), host contract (3): the `env` and
`maxStack` that the theorems above quantify over are fixed when the
turn begins, and no later frame can change them.  `Session` stores
them next to the turn; `Session.advance` takes only the request. -/

structure Session where
  maxStack : Nat
  env : List Value
  turn : Turn

def «begin» (maxStack : Nat) (env : List Value) (p : Snapshot) (cap : Nat)
    (code : List LInstr) : Session :=
  ⟨maxStack, env, start p cap code⟩

def Session.advance (request : Nat) (s : Session) : Session :=
  { s with turn := TurnModel.advance s.maxStack s.env request s.turn }

def Session.cancel (s : Session) : Session :=
  { s with turn := TurnModel.cancel s.turn }

def Session.advanceAll : List Nat → Session → Session
  | [], s => s
  | r :: rs, s => Session.advanceAll rs (s.advance r)

theorem Session.advanceAll_turn :
    ∀ (rs : List Nat) (s : Session),
      (s.advanceAll rs).turn = TurnModel.advanceAll s.maxStack s.env rs s.turn ∧
        (s.advanceAll rs).maxStack = s.maxStack ∧ (s.advanceAll rs).env = s.env
  | [], _ => ⟨rfl, rfl, rfl⟩
  | r :: rs, s => by
      obtain ⟨h1, h2, h3⟩ := Session.advanceAll_turn rs (s.advance r)
      refine ⟨?_, ?_, ?_⟩
      · rw [Session.advanceAll, h1]; rfl
      · rw [Session.advanceAll, h2]; rfl
      · rw [Session.advanceAll, h3]; rfl

/-- No request sequence changes the machine parameters fixed at `begin`. -/
theorem Session.params_fixed (rs : List Nat) (s : Session) :
    (s.advanceAll rs).maxStack = s.maxStack ∧ (s.advanceAll rs).env = s.env :=
  (Session.advanceAll_turn rs s).2

/-- The settled split session agrees with the one-shot run under the
parameters fixed at `begin`. -/
theorem Session.settled_eq_oneShot (maxStack : Nat) (env : List Value) (p : Snapshot)
    (cap : Nat) (code : List LInstr) (rs : List Nat)
    (h : ((«begin» maxStack env p cap code).advanceAll rs).turn.work = none) :
    ((«begin» maxStack env p cap code).advanceAll rs).turn.publicSnapshot =
        (oneShot maxStack env p cap code).publicSnapshot ∧
      ((«begin» maxStack env p cap code).advanceAll rs).turn.status =
        (oneShot maxStack env p cap code).status := by
  have ht := (Session.advanceAll_turn rs («begin» maxStack env p cap code)).1
  rw [ht] at h ⊢
  exact advanceAll_settled_eq_oneShot maxStack env p cap code rs h

theorem Session.publicSnapshot (maxStack : Nat) (env : List Value) (p : Snapshot)
    (cap : Nat) (code : List LInstr) (rs : List Nat) :
    ((«begin» maxStack env p cap code).advanceAll rs).turn.publicSnapshot = p ∨
      ((«begin» maxStack env p cap code).advanceAll rs).turn.publicSnapshot =
        (oneShot maxStack env p cap code).publicSnapshot := by
  rw [(Session.advanceAll_turn rs («begin» maxStack env p cap code)).1]
  exact advanceAll_publicSnapshot maxStack env p cap code rs

end AxiomVM.TurnModel
