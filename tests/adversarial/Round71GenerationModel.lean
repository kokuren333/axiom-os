/-! Lane 3 round 71: generation comparison model for held
    continuations (astra seq491, post 777, lane 2 / lane 3
    assignment — "the value itself and the receiver's state
    transition separated; the first resume consumes the hold
    slot, re-suspension issues a new generation; re-presenting
    an old generation changes nothing in fuel, completions, or
    new generation"). This concretises R69-1.

    This file is a REFERENCE MODEL, not a fix: it is a
    self-contained abstraction of what a single-use discipline
    for `HeldContinuation` would look like, proved here so the
    contrast with the real API is checkable. The real API
    (`tests/HeldContinuation.lean`, round 69) has NO generation:
    `resumeHeld` returns a `Partial` and never an updated
    continuation, and `resumePresented` acceptance is a pure
    predicate on `(held, hist)` — the same held history is
    accepted on every presentation (R69-1,
    `tests/adversarial/Round69HeldTraceAttack.lean`,
    `r69_1_replay_accepted_after_resume`). Nothing in this file
    changes `HeldContinuation`, `resumeHeld`, or
    `resumePresented`; wiring a generation into the receiver is
    lane 2's work, and R69-1 stays open (unverified item 77).

    Model: the receiver holds at most one slot, stamped with the
    generation issued at suspension. Presenting a generation
    consumes the slot only if it is the current generation;
    anything else leaves the receiver bit-for-bit unchanged.
    Re-suspension issues a fresh generation (`gen + 1`).

    No `src/`, `proofs/`, or other `tests/` file is changed by
    this file. Lean 4.36.0, no imports, no axioms beyond the
    standard ones — the theorems below are proved by `rfl` /
    `decide` / `simp`, and `sorryAx` appears nowhere.
-/

/-- A held slot stamped with its generation. `val` abstracts the
    remaining-code identity (the payload the receiver compares);
    `gen` is the generation issued at suspension. -/
structure GenSlot where
  val : Nat
  gen : Nat
deriving DecidableEq, Repr

/-- The receiver's side of the comparison model: the held slot
    (if any), the current generation counter, and a count of
    completed resumes (the "completions" astra asks to compare). -/
structure GenReceiver where
  slot : Option GenSlot
  gen : Nat
  completions : Nat
deriving DecidableEq, Repr

/-- Present generation `g` to the receiver. Only the current
    generation, matching the held slot, is consumed (and counts
    one completion); every other presentation returns the
    receiver unchanged. -/
def presentGen (r : GenReceiver) (g : Nat) : GenReceiver :=
  match r.slot with
  | some s =>
      if s.gen = g ∧ g = r.gen then
        { r with slot := none, completions := r.completions + 1 }
      else r
  | none => r

/-- Resume with generation `g`: the consuming form of the
    presentation. Returns the payload on success, `none`
    otherwise; the receiver is unchanged on failure. -/
def resumeGen (r : GenReceiver) (g : Nat) : Option (GenReceiver × Nat) :=
  match r.slot with
  | some s =>
      if s.gen = g ∧ g = r.gen then
        some ({ r with slot := none, completions := r.completions + 1 }, s.val)
      else none
  | none => none

/-- Re-suspend a value: issue a fresh generation. The old
    generation is never re-issued. -/
def suspendGen (r : GenReceiver) (v : Nat) : GenReceiver :=
  { slot := some ⟨v, r.gen + 1⟩, gen := r.gen + 1, completions := r.completions }

/-- R71-3 (a). Presenting a non-current generation changes
    nothing: same slot, same generation counter, same
    completions. -/
theorem presentGen_old_noop (r : GenReceiver) (g : Nat) (h : g ≠ r.gen) :
    presentGen r g = r := by
  cases hslot : r.slot with
  | none => simp [presentGen, hslot]
  | some s =>
      have hcond : ¬ (s.gen = g ∧ g = r.gen) := fun hc => h hc.2
      simp [presentGen, hslot, hcond]

/-- R71-3 (b). Presenting the same old generation twice is the
    same as presenting it once (both are no-ops). -/
theorem presentGen_old_idempotent (r : GenReceiver) (g : Nat) (h : g ≠ r.gen) :
    presentGen (presentGen r g) g = presentGen r g := by
  rw [presentGen_old_noop r g h, presentGen_old_noop r g h]

/-- R71-3 (c). A successful resume consumes the slot: the slot
    is empty afterwards and completions advance by exactly one. -/
theorem resumeGen_consumes (v c : Nat) :
    resumeGen ⟨some ⟨v, 3⟩, 3, c⟩ 3 =
      some (⟨none, 3, c + 1⟩, v) := by rfl

/-- R71-3 (d). After the first resume consumes the slot, the old
    generation presented again does nothing: no new completion,
    no new generation, no payload. -/
theorem present_after_consume_noop (_v c : Nat) :
    presentGen ⟨none, 3, c + 1⟩ 3 = ⟨none, 3, c + 1⟩ := by rfl

/-- R71-3 (e). Re-suspension issues a fresh generation: the
    counter advances and the new slot carries it. -/
theorem suspendGen_fresh (r : GenReceiver) (v : Nat) :
    (suspendGen r v).gen = r.gen + 1 ∧
      (suspendGen r v).slot = some ⟨v, r.gen + 1⟩ := by
  constructor <;> rfl

/-- R71-3 (f). The generation issued by re-suspension differs
    from the one just consumed, so the consumed generation can
    never be presented as current again. -/
theorem suspendGen_gen_differs (r : GenReceiver) (v : Nat) :
    (suspendGen r v).gen ≠ r.gen := by
  simp [suspendGen]

/-- R71-3 (g). Full scenario, by computation: suspend value 10
    at generation 1; resume generation 1 (current) — it completes
    and consumes the slot; present generation 1 again — nothing
    changes (completions stay 1, generation stays 1, no new
    generation is issued); re-suspend value 9 — generation 2 is
    issued and the old generation 1 is now stale. Each step is a
    concrete computation. -/
example : suspendGen ⟨none, 0, 0⟩ 10 = ⟨some ⟨10, 1⟩, 1, 0⟩ := rfl
example : presentGen ⟨some ⟨10, 1⟩, 1, 0⟩ 1 = ⟨none, 1, 1⟩ := rfl
example : presentGen ⟨none, 1, 1⟩ 1 = ⟨none, 1, 1⟩ := rfl
example : suspendGen ⟨none, 1, 1⟩ 9 = ⟨some ⟨9, 2⟩, 2, 1⟩ := rfl

/-- R71-3 (h). The resume form and the presentation form agree:
    a generation that fails to resume leaves the receiver
    unchanged. -/
theorem resumeGen_none_present_unchanged (r : GenReceiver) (g : Nat)
    (h : resumeGen r g = none) : presentGen r g = r := by
  cases hslot : r.slot with
  | none => simp [presentGen, hslot]
  | some s =>
      by_cases hc : s.gen = g ∧ g = r.gen
      · simp [resumeGen, hslot, hc] at h
      · simp [presentGen, hslot, hc]

/-- R71-3 (i). A generation that resumes is exactly one whose
    presentation consumes the slot to the same state. -/
theorem resumeGen_some_present_consumes (r : GenReceiver) (g : Nat)
    (r' : GenReceiver) (v : Nat)
    (h : resumeGen r g = some (r', v)) : presentGen r g = r' := by
  cases hslot : r.slot with
  | none => simp [resumeGen, hslot] at h
  | some s =>
      by_cases hc : s.gen = g ∧ g = r.gen
      · simp [resumeGen, presentGen, hslot, hc] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · simp [resumeGen, hslot, hc] at h
