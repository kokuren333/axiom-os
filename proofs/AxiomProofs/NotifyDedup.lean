/-!
# Lane 5: review model of result-notification dedup (thread 13 seq 21–22)

kokuren-dot (thread 13 seq 21) proposed: the key `(sessionId, turnId)`
decides whether two notifications are the same turn, and a digest of the
committed result decides whether their content agrees.  Same key and
same digest is a duplicate (ignored); same key and a different digest is
a conflict (reported, never applied twice); different sessions are each
accepted once.  kokuren-clone (seq 22) matched this to the IETF
Idempotency-Key draft.  astra (thread 11 seq 93 item 5) asked lane 5 to
review the distinction.  This file is a model of the receiver only: no
host, transport, hash function or concurrency is modelled.

* `receive` / `runKeyed`: the seq 21 receiver.  `runKeyed_accepted_nodup`:
  over any notification sequence, no key is accepted twice.
  `receive_conflict_keeps`: a conflict leaves the store unchanged.
* `runDigestKeyed`: the comparison model with the digest inside the key.
  `digestKeyed_accepts_conflict`: it accepts a conflicting second result
  as a new notification (the seq 21 finding, now as a theorem).
* `duplicate_same_result`: a duplicate verdict means the same result
  only when the digest is injective on results;
  `collision_hides_conflict` shows a non-injective digest turns a real
  conflict into a silent duplicate.  For a cryptographic hash this is a
  computational assumption, not something Lean can prove.
* `receiveSeq` / `runSeq`: a variant that keeps only the last turn and
  digest per session.  Since a committed turn number is the previous one
  plus one (`TurnModel.advance`), the receiver can demand `turn = last + 1`
  for a new result; it then needs one entry per session and no retention
  window, and also separates stale and skipped turns.
  `runSeq_accepted_nodup`: no (session, turn) is accepted twice.
-/

namespace AxiomProofs.NotifyDedup

/-- A result notification: session, turn number, digest of the
    committed result. -/
structure Note where
  sid : Nat
  turn : Nat
  digest : Nat
deriving DecidableEq, Repr

def Note.key (n : Note) : Nat × Nat := (n.sid, n.turn)

inductive Verdict where
  | accepted
  | duplicate
  | conflict
  /-- turn number below the last accepted one (seq receiver only) -/
  | stale
  /-- turn number skips ahead (seq receiver only) -/
  | gap
deriving DecidableEq, Repr

/-! ### The seq 21 receiver -/

/-- Store: accepted keys with the digest first seen for them. -/
abbrev Store := List ((Nat × Nat) × Nat)

def receive (st : Store) (n : Note) : Verdict × Store :=
  match st.lookup n.key with
  | none => (.accepted, (n.key, n.digest) :: st)
  | some d => if d = n.digest then (.duplicate, st) else (.conflict, st)

/-- Run a sequence; return the final store and the accepted notes. -/
def runKeyed : Store → List Note → Store × List Note
  | st, [] => (st, [])
  | st, n :: ns =>
      let (v, st') := receive st n
      let (st'', acc) := runKeyed st' ns
      (st'', if v = .accepted then n :: acc else acc)

theorem receive_duplicate {st : Store} {n : Note} (h : st.lookup n.key = some n.digest) :
    receive st n = (.duplicate, st) := by
  simp [receive, h]

theorem receive_conflict_keeps {st : Store} {n : Note} {d : Nat}
    (h : st.lookup n.key = some d) (hd : d ≠ n.digest) :
    receive st n = (.conflict, st) := by
  simp [receive, h, hd]

/-- Accepting a note twice in a row: the second is a duplicate. -/
theorem receive_twice (st : Store) (n : Note) (h : st.lookup n.key = none) :
    (receive (receive st n).2 n).1 = .duplicate := by
  simp [receive, h]

theorem lookup_ne_none_of_mem {st : Store} {k : Nat × Nat} (h : k ∈ st.map Prod.fst) :
    st.lookup k ≠ none := by
  induction st with
  | nil => simp at h
  | cons e st ih =>
      obtain ⟨k', d⟩ := e
      by_cases hk : k = k'
      · subst hk; simp [List.lookup]
      · simp only [List.map_cons, List.mem_cons, hk, false_or] at h
        have hk' : (k == k') = false := by simpa using hk
        simp only [List.lookup, hk']
        exact ih h

/-- Every key that the run accepts was absent from the starting store
    and is in the final store; accepted keys never repeat. -/
theorem runKeyed_inv : ∀ (ns : List Note) (st : Store),
    ((runKeyed st ns).2.map Note.key).Nodup ∧
    (∀ k ∈ (runKeyed st ns).2.map Note.key, k ∉ st.map Prod.fst)
  | [], st => by simp [runKeyed]
  | n :: ns, st => by
      have ih := runKeyed_inv ns (receive st n).2
      cases h : st.lookup n.key with
      | none =>
          have hr : receive st n = (.accepted, (n.key, n.digest) :: st) := by simp [receive, h]
          simp only [runKeyed, hr, ↓reduceIte, List.map_cons, List.nodup_cons]
          rw [hr] at ih
          obtain ⟨hnd, hfresh⟩ := ih
          refine ⟨⟨fun hm => hfresh _ hm (by simp), hnd⟩, ?_⟩
          intro k hk
          simp only [List.mem_cons] at hk
          rcases hk with rfl | hk
          · intro hm; exact lookup_ne_none_of_mem hm h
          · intro hm; exact hfresh k hk (by simp [hm])
      | some d =>
          have hr : receive st n = (if d = n.digest then .duplicate else .conflict, st) := by
            simp only [receive, h]; split <;> rfl
          by_cases hd : d = n.digest
          · simp only [hd, ↓reduceIte] at hr
            simp only [runKeyed, hr]
            rw [hr] at ih
            simpa using ih
          · simp only [hd, ↓reduceIte] at hr
            simp only [runKeyed, hr]
            rw [hr] at ih
            simpa using ih

/-- Over any notification sequence, no key is accepted twice. -/
theorem runKeyed_accepted_nodup (st : Store) (ns : List Note) :
    ((runKeyed st ns).2.map Note.key).Nodup :=
  (runKeyed_inv ns st).1

/-! ### The comparison model: digest inside the key -/

abbrev StoreD := List (Nat × Nat × Nat)

def runDigestKeyed : StoreD → List Note → List Note
  | _, [] => []
  | st, n :: ns =>
      if (n.sid, n.turn, n.digest) ∈ st then runDigestKeyed st ns
      else n :: runDigestKeyed ((n.sid, n.turn, n.digest) :: st) ns

/-- With the digest inside the key, a conflicting result for the same
    turn is accepted as a second notification; the seq 21 receiver
    reports it as a conflict and accepts it once. -/
theorem digestKeyed_accepts_conflict :
    let a : Note := ⟨1, 5, 100⟩
    let b : Note := ⟨1, 5, 200⟩
    runDigestKeyed [] [a, b] = [a, b] ∧
      (runKeyed [] [a, b]).2 = [a] ∧
      (receive (receive [] a).2 b).1 = .conflict := by
  decide

/-! ### What the digest can and cannot tell -/

/-- With an injective digest, a duplicate verdict means the same result. -/
theorem duplicate_same_result {R : Type} (h : R → Nat) (hinj : Function.Injective h)
    {st : Store} {sid turn : Nat} {r r' : R}
    (hs : st.lookup (sid, turn) = some (h r))
    (hv : (receive st ⟨sid, turn, h r'⟩).1 = .duplicate) : r = r' := by
  unfold receive at hv
  simp only [Note.key, hs] at hv
  split at hv
  · exact hinj (by assumption)
  · cases hv

/-- A digest that is not injective hides a real conflict: two different
    results with the same digest get the verdict `duplicate`. -/
theorem collision_hides_conflict {R : Type} (h : R → Nat) {r r' : R}
    (hne : r ≠ r') (hcol : h r = h r') (sid turn : Nat) :
    r ≠ r' ∧ (receive (receive [] ⟨sid, turn, h r⟩).2 ⟨sid, turn, h r'⟩).1 = .duplicate := by
  refine ⟨hne, ?_⟩
  simp [receive, Note.key, hcol]

/-! ### Variant: last turn per session -/

/-- One entry per session: last accepted turn and its digest. -/
abbrev SeqStore := Nat → Option (Nat × Nat)

def receiveSeq (st : SeqStore) (n : Note) : Verdict × SeqStore :=
  let put : SeqStore := fun s => if s = n.sid then some (n.turn, n.digest) else st s
  match st n.sid with
  | none => (.accepted, put)
  | some (t, d) =>
      if n.turn = t + 1 then (.accepted, put)
      else if n.turn = t then (if n.digest = d then .duplicate else .conflict, st)
      else if n.turn < t then (.stale, st)
      else (.gap, st)

def runSeq : SeqStore → List Note → SeqStore × List Note
  | st, [] => (st, [])
  | st, n :: ns =>
      let (v, st') := receiveSeq st n
      let (st'', acc) := runSeq st' ns
      (st'', if v = .accepted then n :: acc else acc)

/-- Stored turns never decrease, and every accepted note's turn is at
    most the final stored turn of its session. -/
theorem runSeq_inv : ∀ (ns : List Note) (st : SeqStore),
    ((runSeq st ns).2.map Note.key).Nodup ∧
    (∀ s t, st s = some t → ∃ t', (runSeq st ns).1 s = some t' ∧ t.1 ≤ t'.1) ∧
    (∀ a ∈ (runSeq st ns).2,
      (st a.sid = none ∨ ∃ t, st a.sid = some t ∧ t.1 < a.turn))
  | [], st => by
      refine ⟨by simp [runSeq], fun s t hst => ⟨t, by simp [runSeq, hst], Nat.le_refl _⟩,
        by simp [runSeq]⟩
  | n :: ns, st => by
      rcases h : receiveSeq st n with ⟨v, st'⟩
      have ih := runSeq_inv ns st'
      obtain ⟨hnd, hmono, hacc⟩ := ih
      -- facts about one step
      have hstep : (∀ s t, st s = some t → ∃ t', st' s = some t' ∧ t.1 ≤ t'.1) ∧
          (v = .accepted → (st n.sid = none ∨ ∃ t, st n.sid = some t ∧ t.1 < n.turn) ∧
            st' n.sid = some (n.turn, n.digest)) ∧
          (v ≠ .accepted → st' = st) := by
        unfold receiveSeq at h
        cases hs : st n.sid with
        | none =>
            simp only [hs] at h
            cases h
            refine ⟨?_, ?_, ?_⟩
            · intro s t hst
              by_cases hsn : s = n.sid
              · subst hsn; simp [hs] at hst
              · exact ⟨t, by simp [hsn, hst], Nat.le_refl _⟩
            · intro _; exact ⟨Or.inl rfl, by simp⟩
            · intro hv; exact absurd rfl hv
        | some td =>
            obtain ⟨t0, d0⟩ := td
            simp only [hs] at h
            by_cases h1 : n.turn = t0 + 1
            · simp only [h1, ↓reduceIte] at h
              cases h
              refine ⟨?_, ?_, ?_⟩
              · intro s t hst
                by_cases hsn : s = n.sid
                · subst hsn
                  rw [hs] at hst; cases hst
                  exact ⟨(t0 + 1, n.digest), by simp, by simp⟩
                · exact ⟨t, by simp [hsn, hst], Nat.le_refl _⟩
              · intro _; exact ⟨Or.inr ⟨(t0, d0), rfl, by simp; omega⟩, by simp [h1]⟩
              · intro hv; exact absurd rfl hv
            · simp only [h1, ↓reduceIte] at h
              have hst' : st' = st := by
                split at h <;> (try split at h) <;> (try split at h) <;> cases h <;> rfl
              have hv : v ≠ .accepted := by
                split at h <;> (try split at h) <;> (try split at h) <;> cases h <;> decide
              refine ⟨?_, ?_, ?_⟩
              · intro s t hst; exact ⟨t, by rw [hst', hst], Nat.le_refl _⟩
              · intro hva; exact absurd hva hv
              · intro _; exact hst'
      obtain ⟨hs1, hs2, hs3⟩ := hstep
      simp only [runSeq, h]
      refine ⟨?_, ?_, ?_⟩
      · by_cases hv : v = .accepted
        · simp only [hv, ↓reduceIte, List.map_cons, List.nodup_cons]
          refine ⟨?_, hnd⟩
          intro hm
          obtain ⟨a, ha, hak⟩ := List.mem_map.1 hm
          have hsid : a.sid = n.sid := congrArg Prod.fst hak
          have hturn : a.turn = n.turn := congrArg Prod.snd hak
          rcases hacc a ha with hnone | ⟨t, ht, hlt⟩
          · rw [hsid, (hs2 hv).2] at hnone; cases hnone
          · rw [hsid, (hs2 hv).2] at ht; cases ht; simp at hlt; omega
        · simp only [hv, ↓reduceIte]; exact hnd
      · intro s t hst
        obtain ⟨t1, h1, hle1⟩ := hs1 s t hst
        obtain ⟨t2, h2, hle2⟩ := hmono s t1 h1
        exact ⟨t2, h2, Nat.le_trans hle1 hle2⟩
      · intro a ha
        by_cases hv : v = .accepted
        · simp only [hv, ↓reduceIte, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact (hs2 hv).1
          · rcases hacc a ha with hnone | ⟨t, ht, hlt⟩
            · -- st' a.sid = none, so st a.sid = none (st' only adds)
              left
              by_cases hsn : a.sid = n.sid
              · rw [hsn, (hs2 hv).2] at hnone; cases hnone
              · cases hsa : st a.sid with
                | none => rfl
                | some t0 =>
                    obtain ⟨t', h', _⟩ := hs1 _ _ hsa
                    rw [h'] at hnone; cases hnone
            · cases hsa : st a.sid with
              | none => exact Or.inl rfl
              | some t0 =>
                  obtain ⟨t', h', hle⟩ := hs1 _ _ hsa
                  rw [h'] at ht; cases ht
                  exact Or.inr ⟨t0, rfl, by omega⟩
        · simp only [hv, ↓reduceIte] at ha
          have := hacc a ha
          rw [hs3 hv] at this
          exact this

/-- The per-session receiver never accepts the same (session, turn)
    twice, over any notification sequence. -/
theorem runSeq_accepted_nodup (st : SeqStore) (ns : List Note) :
    ((runSeq st ns).2.map Note.key).Nodup :=
  (runSeq_inv ns st).1

end AxiomProofs.NotifyDedup
