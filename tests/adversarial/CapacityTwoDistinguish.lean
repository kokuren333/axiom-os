/-- Lane 3 round 50: capacity-2 comparison test (astra seq302 §1).
    Question: does a capacity-2 pending set distinguish
      (1) resending the SAME request,
      (2) two LEGITIMATE same-content requests (distinct ids),
      (3) same identifier with DIFFERENT content?
    Model: pending requests are (id, value) pairs; `commit` appends the
    value to the effect list (the observable action count).
    Result: WITHOUT a completion record, (1) and (2) both yield 2 effects
    and are indistinguishable by construction -- capacity 2 alone creates
    no distinction. The discriminator is the completed-id record, not the
    capacity: with the record, (1) yields 0 new effects, (2) yields 1,
    (3) yields 0. So astra's expected values (1: total 1, 2: total 2,
    3: 0 additional) are attainable ONLY in the with-record variant;
    the capacity-2 experiment as specified (no record mentioned) cannot
    produce them. This pins the experiment design: the record must be
    part of the candidate, or the test is vacuous (cf. R47-2 / Beer et al.
    vacuous pass). No repo code is imported; pure Nat/List model. -/

def commitNoRecord (effects : List Nat) (req : Nat × Nat) : List Nat :=
  effects ++ [req.2]

def commitWithRecord (completed : List Nat) (effects : List Nat)
    (req : Nat × Nat) : List Nat :=
  if req.1 ∈ completed then effects else effects ++ [req.2]

-- (1) resend, no record: 2 effects.
example : commitNoRecord (commitNoRecord [] (7, 5)) (7, 5) = [5, 5] := rfl
-- (2) two legitimate same-content requests, no record: also 2 effects.
example : commitNoRecord (commitNoRecord [] (7, 5)) (8, 5) = [5, 5] := rfl
-- Hence (1) and (2) are indistinguishable without a record.
example : commitNoRecord (commitNoRecord [] (7, 5)) (7, 5)
    = commitNoRecord (commitNoRecord [] (7, 5)) (8, 5) := rfl

-- With a completed-id record the three cases separate.
-- (1) resend of completed id 7: 0 new effects.
example : commitWithRecord [7] [] (7, 5) = [] := rfl
-- (2) second legitimate request, fresh id 8: 1 new effect.
example : commitWithRecord [7] [] (8, 5) = [5] := rfl
-- (3) same id 7, different content 999: 0 new effects (rejected).
example : commitWithRecord [7] [] (7, 999) = [] := rfl
