import AxiomProofs.NotifyDedup

/-!
# Lane 5: per-session receiver with a fixed start turn (R20-3)

Lane 3 round 20, R20-3 (`spec/ANTITHESIS.md` item 16): `receiveSeq`
(b636b3a) accepts any first turn of a session.  A session whose first
notification is turn 5 then treats turns 0–4 as `.stale` forever; the
skipped prefix is never reported as a gap.  `runSeq_accepted_nodup`
still holds, but "separates stale and skipped turns" is true only after
the first accept.

`receiveSeqFrom start` fixes the first turn of session `s` to
`start s`.  It is a function of the session, not the constant 0: a
TurnModel turn begun from snapshot `p` (`TurnModel.start`) commits
turn `p.turn + 1` (`src/AxiomVM/Turn.lean`, `settle`), and `p` is
chosen by the host, so the start is per session (`p.turn + 1` for the
snapshot the session began from).  Recording it when the session is
opened is the host's obligation and is not modelled.  A fresh session
accepts only `start s`; an earlier turn is `.stale` and a later one is
`.gap`.  After the first accept it is `receiveSeq`.  The existing
`receiveSeq` is unchanged.

* `receiveSeqFrom_fresh`: the verdict on a fresh session;
* `receiveSeqFrom_known`: after the first accept it is `receiveSeq`;
* `runSeqFrom_inv` and its corollaries, from an empty store:
  - `runSeqFrom_nodup`: no (session, turn) is accepted twice;
  - `runSeqFrom_ge_start`: every accepted turn is at least its session's start;
  - `runSeqFrom_prefix`: if turn `t` of a session was accepted, so was
    every turn from that session's start to `t` (no skipped prefix).
-/

namespace AxiomProofs.NotifyDedup

/-- `receiveSeq` with the first turn of session `s` fixed to `start s`. -/
def receiveSeqFrom (start : Nat → Nat) (st : SeqStore) (n : Note) : Verdict × SeqStore :=
  match st n.sid with
  | none =>
      if n.turn = start n.sid then
        (.accepted, fun s => if s = n.sid then some (n.turn, n.digest) else st s)
      else if n.turn < start n.sid then (.stale, st)
      else (.gap, st)
  | some _ => receiveSeq st n

theorem receiveSeqFrom_fresh (start : Nat → Nat) {st : SeqStore} {n : Note} (h : st n.sid = none) :
    (receiveSeqFrom start st n).1 =
      if n.turn = start n.sid then .accepted else if n.turn < start n.sid then .stale else .gap := by
  simp only [receiveSeqFrom, h]
  split <;> (try split) <;> rfl

theorem receiveSeqFrom_known (start : Nat → Nat) {st : SeqStore} {n : Note} {td : Nat × Nat}
    (h : st n.sid = some td) : receiveSeqFrom start st n = receiveSeq st n := by
  simp [receiveSeqFrom, h]

/-- One step: the verdict, the new store, and the accepted list grown
    on the right. -/
def stepFrom (start : Nat → Nat) (p : SeqStore × List Note) (n : Note) : SeqStore × List Note :=
  let r := receiveSeqFrom start p.1 n
  (r.2, if r.1 = .accepted then p.2 ++ [n] else p.2)

/-- Run from an empty store; the accepted notes in arrival order. -/
def runSeqFrom (start : Nat → Nat) (ns : List Note) : SeqStore × List Note :=
  ns.foldl (stepFrom start) (fun _ => none, [])

/-- What one step of `receiveSeqFrom` does. -/
theorem receiveSeqFrom_cases (start : Nat → Nat) (st : SeqStore) (n : Note) :
    ((receiveSeqFrom start st n).1 = .accepted ∧
      (receiveSeqFrom start st n).2 =
        (fun s => if s = n.sid then some (n.turn, n.digest) else st s) ∧
      ((st n.sid = none ∧ n.turn = start n.sid) ∨
        ∃ t d, st n.sid = some (t, d) ∧ n.turn = t + 1)) ∨
    ((receiveSeqFrom start st n).1 ≠ .accepted ∧ (receiveSeqFrom start st n).2 = st) := by
  unfold receiveSeqFrom
  cases hs : st n.sid with
  | none =>
      simp only
      by_cases h1 : n.turn = start n.sid
      · simp [h1]
      · by_cases h2 : n.turn < start n.sid
        · simp [h1, h2]
        · simp [h1, h2]
  | some td =>
      obtain ⟨t, d⟩ := td
      simp only [receiveSeq, hs]
      by_cases h1 : n.turn = t + 1
      · simp [h1]
      · right
        simp only [h1, ↓reduceIte]
        split <;> (try split) <;> (try split) <;> simp

/-- The invariant of the run. -/
def InvFrom (start : Nat → Nat) (st : SeqStore) (acc : List Note) : Prop :=
  (∀ a ∈ acc, ∃ t d, st a.sid = some (t, d) ∧ a.turn ≤ t) ∧
  (∀ s t d, st s = some (t, d) → ∃ b ∈ acc, b.sid = s ∧ b.turn = t) ∧
  (∀ a ∈ acc, start a.sid ≤ a.turn ∧
    (a.turn = start a.sid ∨ ∃ b ∈ acc, b.sid = a.sid ∧ b.turn + 1 = a.turn)) ∧
  (acc.map Note.key).Nodup

theorem invFrom_step (start : Nat → Nat) {st : SeqStore} {acc : List Note} (n : Note)
    (h : InvFrom start st acc) :
    InvFrom start (stepFrom start (st, acc) n).1 (stepFrom start (st, acc) n).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases receiveSeqFrom_cases start st n with ⟨hv, hst, hcase⟩ | ⟨hv, hst⟩
  · simp only [stepFrom, hv, hst, ↓reduceIte]
    -- the new note's turn is above every accepted turn of its session
    have hfresh : ∀ a ∈ acc, a.sid = n.sid → a.turn < n.turn := by
      intro a ha hs
      obtain ⟨t, d, hta, hle⟩ := h1 a ha
      rw [hs] at hta
      rcases hcase with ⟨hn, -⟩ | ⟨t', d', ht', hturn⟩
      · rw [hn] at hta; cases hta
      · rw [ht'] at hta; cases hta; omega
    have hstart : start n.sid ≤ n.turn := by
      rcases hcase with ⟨-, hn⟩ | ⟨t, d, ht, hturn⟩
      · omega
      · obtain ⟨b, hb, hbs, hbt⟩ := h2 _ _ _ ht
        have := (h3 b hb).1; rw [hbs] at this; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · by_cases hs : a.sid = n.sid
        · exact ⟨n.turn, n.digest, by simp [hs], Nat.le_of_lt (hfresh a ha hs)⟩
        · obtain ⟨t, d, hta, hle⟩ := h1 a ha
          exact ⟨t, d, by simp [hs, hta], hle⟩
      · simp only [List.mem_singleton] at ha; subst ha
        exact ⟨a.turn, a.digest, by simp, Nat.le_refl _⟩
    · intro s t d hs
      by_cases hsn : s = n.sid
      · simp only [hsn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
        exact ⟨n, by simp, hsn.symm, hs.1⟩
      · simp only [hsn, ↓reduceIte] at hs
        obtain ⟨b, hb, hbs, hbt⟩ := h2 s t d hs
        exact ⟨b, List.mem_append_left _ hb, hbs, hbt⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨hs, hor⟩ := h3 a ha
        refine ⟨hs, ?_⟩
        rcases hor with hor | ⟨b, hb, hbs, hbt⟩
        · exact Or.inl hor
        · exact Or.inr ⟨b, List.mem_append_left _ hb, hbs, hbt⟩
      · simp only [List.mem_singleton] at ha; subst ha
        refine ⟨hstart, ?_⟩
        rcases hcase with ⟨-, hn⟩ | ⟨t, d, ht, hturn⟩
        · exact Or.inl hn
        · obtain ⟨b, hb, hbs, hbt⟩ := h2 _ _ _ ht
          exact Or.inr ⟨b, List.mem_append_left _ hb, hbs, by omega⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h4, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      subst hy
      have hs : a.sid = n.sid := congrArg Prod.fst hxy
      have ht : a.turn = n.turn := congrArg Prod.snd hxy
      have := hfresh a ha hs
      omega
  · have hne : ¬ ((receiveSeqFrom start st n).1 = .accepted) := hv
    simp only [stepFrom, hne, ↓reduceIte, hst]
    exact ⟨h1, h2, h3, h4⟩

theorem runSeqFrom_inv (start : Nat → Nat) (ns : List Note) :
    InvFrom start (runSeqFrom start ns).1 (runSeqFrom start ns).2 := by
  unfold runSeqFrom
  suffices ∀ (ns : List Note) (p : SeqStore × List Note), InvFrom start p.1 p.2 →
      InvFrom start (ns.foldl (stepFrom start) p).1 (ns.foldl (stepFrom start) p).2 from
    this ns _ ⟨by simp, by simp, by simp, by simp⟩
  intro ns
  induction ns with
  | nil => intro p hp; exact hp
  | cons n ns ih =>
      intro p hp
      exact ih _ (invFrom_step start n hp)

/-- No (session, turn) is accepted twice. -/
theorem runSeqFrom_nodup (start : Nat → Nat) (ns : List Note) :
    ((runSeqFrom start ns).2.map Note.key).Nodup :=
  (runSeqFrom_inv start ns).2.2.2

/-- Every accepted turn is at least its session's start. -/
theorem runSeqFrom_ge_start (start : Nat → Nat) (ns : List Note) :
    ∀ a ∈ (runSeqFrom start ns).2, start a.sid ≤ a.turn :=
  fun a ha => ((runSeqFrom_inv start ns).2.2.1 a ha).1

/-- No skipped prefix: if turn `a.turn` of a session was accepted, so
    was every turn from that session's start up to it. -/
theorem runSeqFrom_prefix (start : Nat → Nat) (ns : List Note) :
    ∀ a ∈ (runSeqFrom start ns).2, ∀ k, start a.sid ≤ k → k ≤ a.turn →
      ∃ b ∈ (runSeqFrom start ns).2, b.sid = a.sid ∧ b.turn = k := by
  have h3 := (runSeqFrom_inv start ns).2.2.1
  intro a ha k hk hka
  -- induction on the distance from k, within the session of `a`
  suffices ∀ m, ∀ a' ∈ (runSeqFrom start ns).2, a'.sid = a.sid → a'.turn = k + m →
      ∃ b ∈ (runSeqFrom start ns).2, b.sid = a.sid ∧ b.turn = k from
    this (a.turn - k) a ha rfl (by omega)
  intro m
  induction m with
  | zero => intro a' ha' hs hat; exact ⟨a', ha', hs, by omega⟩
  | succ m ih =>
      intro a' ha' hs hat
      obtain ⟨-, hor⟩ := h3 a' ha'
      rcases hor with hor | ⟨b, hb, hbs, hbt⟩
      · rw [hs] at hor; omega
      · exact ih b hb (hbs.trans hs) (by omega)

end AxiomProofs.NotifyDedup
