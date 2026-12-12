import AxiomLang.Entry
import AxiomProofs.Completeness

/-!
# Entry-point (`checkClosed`) soundness, fidelity, completeness

The gate fixes the context to `[]` and the expected type to `τ`
(see `src/AxiomLang/Entry.lean` for why).  These theorems state
exactly what acceptance and rejection mean, in terms of the
independent declarative relation `HasType`:

- `checkClosed_hasType`: acceptance ⇒ `HasType [] r τ`.
- `checkClosed_erase`: the accepted program erases back to the
  submitted `r` (the gate does not rewrite what it accepted).
- `hasType_checkClosed`: `HasType [] r τ` ⇒ acceptance.
- `checkClosed_none_iff`: rejection ⇔ no declarative typing at `τ`
  in the empty context (no false negatives, and no acceptance of
  open or wrongly-typed programs).
-/

namespace AxiomLang

/-- Soundness: gate acceptance implies declarative typing at the
expected type in the empty context. -/
theorem checkClosed_hasType {τ : Ty} {r : Raw} {e : Expr [] τ}
    (h : checkClosed τ r = some e) : HasType [] r τ := by
  obtain ⟨e₀, h₀⟩ := expect_infer h
  exact infer_hasType r [] τ e₀ h₀

/-- Fidelity: the accepted typed program is the submitted program. -/
theorem checkClosed_erase {τ : Ty} {r : Raw} {e : Expr [] τ}
    (h : checkClosed τ r = some e) : e.erase = r := by
  obtain ⟨σ, e₀, h₀, herase⟩ := expect_erase h
  rw [herase]
  exact infer_erase r [] σ e₀ h₀

/-- Completeness: a closed program with declarative type `τ` is
accepted by the gate at `τ`. -/
theorem hasType_checkClosed {τ : Ty} {r : Raw}
    (h : HasType [] r τ) : ∃ e : Expr [] τ, checkClosed τ r = some e := by
  obtain ⟨e, he⟩ := hasType_infer h
  exact ⟨e, by simp [checkClosed, he, expect_self]⟩

/-- Rejection is exact: the gate rejects iff the program has no
declarative typing at the expected type in the empty context.
In particular an open program (free variable) and a program of a
different type are both rejected, and nothing well-typed at `τ`
is rejected. -/
theorem checkClosed_none_iff {τ : Ty} {r : Raw} :
    checkClosed τ r = none ↔ ¬ HasType [] r τ := by
  constructor
  · intro hnone htype
    obtain ⟨e, he⟩ := hasType_checkClosed htype
    rw [hnone] at he
    cases he
  · intro hnot
    cases h : checkClosed τ r with
    | none => rfl
    | some e => exact absurd (checkClosed_hasType h) hnot

/-- Execution entry point, soundness direction: if `runClosed`
produces a value, the gate accepted the program (the value is the
evaluation of the accepted typed program, which erases back to the
submitted `r`) and the program declaratively has type `τ` in the
empty context.  No rejected program is ever evaluated. -/
theorem runClosed_some {τ : Ty} {r : Raw} {v : τ.denote}
    (h : runClosed τ r = some v) :
    ∃ e : Expr [] τ, checkClosed τ r = some e ∧ e.eval .nil = v ∧
      e.erase = r ∧ HasType [] r τ := by
  unfold runClosed at h
  cases hc : checkClosed τ r with
  | none => simp [hc] at h
  | some e =>
      simp [hc] at h
      exact ⟨e, rfl, h, checkClosed_erase hc, checkClosed_hasType hc⟩

/-- Execution entry point, completeness direction: every closed
program with declarative type `τ` runs to some value. -/
theorem hasType_runClosed {τ : Ty} {r : Raw}
    (h : HasType [] r τ) : ∃ v : τ.denote, runClosed τ r = some v := by
  obtain ⟨e, he⟩ := hasType_checkClosed h
  exact ⟨e.eval .nil, by simp [runClosed, he]⟩

/-- Rejection at the execution entry point is exact: `runClosed`
refuses iff the program has no declarative typing at `τ` in the
empty context (open programs and wrong-type programs included). -/
theorem runClosed_none_iff {τ : Ty} {r : Raw} :
    runClosed τ r = none ↔ ¬ HasType [] r τ := by
  constructor
  · intro hnone htype
    obtain ⟨v, hv⟩ := hasType_runClosed htype
    rw [hnone] at hv
    cases hv
  · intro hnot
    cases h : runClosed τ r with
    | none => rfl
    | some v =>
        obtain ⟨_, _, _, _, htype⟩ := runClosed_some h
        exact absurd htype hnot

/-- Every raw program has positive size (no zero-size submission
slips under a `maxSize = 0` gate). -/
theorem Raw.size_pos (r : Raw) : 0 < r.size := by
  cases r <;> simp [Raw.size]

/-- Bounded-gate soundness: acceptance implies both closed
declarative typing at `τ` and the size bound. -/
theorem checkClosedBounded_some {maxSize : Nat} {τ : Ty} {r : Raw}
    {e : Expr [] τ} (h : checkClosedBounded maxSize τ r = some e) :
    HasType [] r τ ∧ r.size ≤ maxSize ∧ e.erase = r := by
  unfold checkClosedBounded at h
  split at h
  · rename_i hsize
    exact ⟨checkClosed_hasType h, hsize, checkClosed_erase h⟩
  · cases h

/-- Bounded-gate completeness: a closed program of type `τ` within
the size bound is accepted. -/
theorem hasType_checkClosedBounded {maxSize : Nat} {τ : Ty} {r : Raw}
    (htype : HasType [] r τ) (hsize : r.size ≤ maxSize) :
    ∃ e : Expr [] τ, checkClosedBounded maxSize τ r = some e := by
  obtain ⟨e, he⟩ := hasType_checkClosed htype
  exact ⟨e, by simp [checkClosedBounded, hsize, he]⟩

/-- Bounded-gate rejection is exact: rejection iff the program is
oversize or has no closed declarative typing at `τ`.  In
particular nothing well-typed within the bound is rejected, and
nothing oversize or ill-typed/open is accepted. -/
theorem checkClosedBounded_none_iff {maxSize : Nat} {τ : Ty}
    {r : Raw} :
    checkClosedBounded maxSize τ r = none ↔
      maxSize < r.size ∨ ¬ HasType [] r τ := by
  constructor
  · intro hnone
    by_cases hsize : r.size ≤ maxSize
    · right
      intro htype
      obtain ⟨e, he⟩ := hasType_checkClosedBounded htype hsize
      rw [hnone] at he
      cases he
    · left
      omega
  · intro h
    cases h with
    | inl hsize =>
        simp [checkClosedBounded, Nat.not_le.mpr hsize]
    | inr hnot =>
        unfold checkClosedBounded
        split
        · exact checkClosed_none_iff.mpr hnot
        · rfl

/-- Bounded execution, soundness: a produced value means the bounded
gate accepted (typing at `τ`, size within bound, erasure fidelity)
and the value is that program's evaluation. -/
theorem runClosedBounded_some {maxSize : Nat} {τ : Ty} {r : Raw}
    {v : τ.denote} (h : runClosedBounded maxSize τ r = some v) :
    ∃ e : Expr [] τ, checkClosedBounded maxSize τ r = some e ∧
      e.eval .nil = v ∧ e.erase = r ∧ HasType [] r τ ∧
      r.size ≤ maxSize := by
  unfold runClosedBounded at h
  cases hc : checkClosedBounded maxSize τ r with
  | none => simp [hc] at h
  | some e =>
      simp [hc] at h
      obtain ⟨htype, hsize, herase⟩ := checkClosedBounded_some hc
      exact ⟨e, rfl, h, herase, htype, hsize⟩

/-- Bounded execution, completeness: every closed program of type
`τ` within the size bound runs to some value. -/
theorem hasType_runClosedBounded {maxSize : Nat} {τ : Ty} {r : Raw}
    (htype : HasType [] r τ) (hsize : r.size ≤ maxSize) :
    ∃ v : τ.denote, runClosedBounded maxSize τ r = some v := by
  obtain ⟨e, he⟩ := hasType_checkClosedBounded htype hsize
  exact ⟨e.eval .nil, by simp [runClosedBounded, he]⟩

/-- Bounded execution rejection is exact: refusal iff oversize or no
closed declarative typing at `τ`. -/
theorem runClosedBounded_none_iff {maxSize : Nat} {τ : Ty} {r : Raw} :
    runClosedBounded maxSize τ r = none ↔
      maxSize < r.size ∨ ¬ HasType [] r τ := by
  constructor
  · intro hnone
    by_cases hsize : r.size ≤ maxSize
    · right
      intro htype
      obtain ⟨v, hv⟩ := hasType_runClosedBounded htype hsize
      rw [hnone] at hv
      cases hv
    · left
      omega
  · intro h
    cases h with
    | inl hsize =>
        simp [runClosedBounded, checkClosedBounded, Nat.not_le.mpr hsize]
    | inr hnot =>
        unfold runClosedBounded checkClosedBounded
        split
        · simp [checkClosed_none_iff.mpr hnot]
        · rfl


/-- Every type annotation has positive size. -/
theorem Ty.size_pos (τ : Ty) : 0 < τ.size := by
  cases τ <;> simp [Ty.size]

/-- Node count is bounded by literal-aware weight: a weight bound is
at least as strong as the same numeric size bound. -/
theorem Raw.size_le_weight (r : Raw) : r.size ≤ r.weight := by
  induction r <;> simp [Raw.size, Raw.weight] <;> omega

/-- Every written natural-number literal is bounded by the weight:
in particular a written `repeat` count cannot exceed the weight of
the whole submission, however small its node count. -/
theorem Raw.maxNatLit_le_weight (r : Raw) : r.maxNatLit ≤ r.weight := by
  induction r <;>
    simp [Raw.maxNatLit, Raw.weight] <;> omega

/-- A lambda's annotation size is bounded by the weight of the whole
lambda, so a deeply nested arrow annotation cannot slip under a
weight bound for free. -/
theorem Raw.lam_tySize_le_weight (dom : Ty) (body : Raw) :
    dom.size ≤ (Raw.lam dom body).weight := by
  simp only [Raw.weight]; omega

/-- Weighted-gate soundness: acceptance implies closed declarative
typing at `τ`, the weight bound, erasure fidelity, and consequently
bounds on node count and on every written natural-number literal. -/
theorem checkClosedWeighted_some {maxWeight : Nat} {τ : Ty} {r : Raw}
    {e : Expr [] τ} (h : checkClosedWeighted maxWeight τ r = some e) :
    HasType [] r τ ∧ r.weight ≤ maxWeight ∧ e.erase = r ∧
      r.size ≤ maxWeight ∧ r.maxNatLit ≤ maxWeight := by
  unfold checkClosedWeighted at h
  split at h
  · rename_i hw
    exact ⟨checkClosed_hasType h, hw, checkClosed_erase h,
      Nat.le_trans r.size_le_weight hw,
      Nat.le_trans r.maxNatLit_le_weight hw⟩
  · cases h

/-- Weighted-gate completeness: a closed program of type `τ` within
the weight bound is accepted. -/
theorem hasType_checkClosedWeighted {maxWeight : Nat} {τ : Ty}
    {r : Raw} (htype : HasType [] r τ) (hw : r.weight ≤ maxWeight) :
    ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e := by
  obtain ⟨e, he⟩ := hasType_checkClosed htype
  exact ⟨e, by simp [checkClosedWeighted, hw, he]⟩

/-- Weighted-gate rejection is exact: rejection iff overweight or no
closed declarative typing at `τ`. -/
theorem checkClosedWeighted_none_iff {maxWeight : Nat} {τ : Ty}
    {r : Raw} :
    checkClosedWeighted maxWeight τ r = none ↔
      maxWeight < r.weight ∨ ¬ HasType [] r τ := by
  constructor
  · intro hnone
    by_cases hw : r.weight ≤ maxWeight
    · right
      intro htype
      obtain ⟨e, he⟩ := hasType_checkClosedWeighted htype hw
      rw [hnone] at he
      cases he
    · left
      omega
  · intro h
    cases h with
    | inl hw =>
        simp [checkClosedWeighted, Nat.not_le.mpr hw]
    | inr hnot =>
        unfold checkClosedWeighted
        split
        · exact checkClosed_none_iff.mpr hnot
        · rfl

/-- Weighted execution, soundness: a produced value means the
weighted gate accepted (typing, weight bound, fidelity, literal
bound) and the value is that program's evaluation. -/
theorem runClosedWeighted_some {maxWeight : Nat} {τ : Ty} {r : Raw}
    {v : τ.denote} (h : runClosedWeighted maxWeight τ r = some v) :
    ∃ e : Expr [] τ, checkClosedWeighted maxWeight τ r = some e ∧
      e.eval .nil = v ∧ e.erase = r ∧ HasType [] r τ ∧
      r.weight ≤ maxWeight ∧ r.maxNatLit ≤ maxWeight := by
  unfold runClosedWeighted at h
  cases hc : checkClosedWeighted maxWeight τ r with
  | none => simp [hc] at h
  | some e =>
      simp [hc] at h
      obtain ⟨htype, hw, herase, _, hmax⟩ := checkClosedWeighted_some hc
      exact ⟨e, rfl, h, herase, htype, hw, hmax⟩

/-- Weighted execution, completeness: every closed program of type
`τ` within the weight bound runs to some value. -/
theorem hasType_runClosedWeighted {maxWeight : Nat} {τ : Ty}
    {r : Raw} (htype : HasType [] r τ) (hw : r.weight ≤ maxWeight) :
    ∃ v : τ.denote, runClosedWeighted maxWeight τ r = some v := by
  obtain ⟨e, he⟩ := hasType_checkClosedWeighted htype hw
  exact ⟨e.eval .nil, by simp [runClosedWeighted, he]⟩

/-- Weighted execution rejection is exact: refusal iff overweight or
no closed declarative typing at `τ`. -/
theorem runClosedWeighted_none_iff {maxWeight : Nat} {τ : Ty}
    {r : Raw} :
    runClosedWeighted maxWeight τ r = none ↔
      maxWeight < r.weight ∨ ¬ HasType [] r τ := by
  constructor
  · intro hnone
    by_cases hw : r.weight ≤ maxWeight
    · right
      intro htype
      obtain ⟨v, hv⟩ := hasType_runClosedWeighted htype hw
      rw [hnone] at hv
      cases hv
    · left
      omega
  · intro h
    cases h with
    | inl hw =>
        simp [runClosedWeighted, checkClosedWeighted, Nat.not_le.mpr hw]
    | inr hnot =>
        unfold runClosedWeighted checkClosedWeighted
        split
        · simp [checkClosed_none_iff.mpr hnot]
        · rfl

end AxiomLang

#print axioms AxiomLang.checkClosed_hasType
#print axioms AxiomLang.checkClosed_erase
#print axioms AxiomLang.hasType_checkClosed
#print axioms AxiomLang.checkClosed_none_iff
#print axioms AxiomLang.runClosed_some
#print axioms AxiomLang.hasType_runClosed
#print axioms AxiomLang.runClosed_none_iff
#print axioms AxiomLang.Raw.size_pos
#print axioms AxiomLang.checkClosedBounded_some
#print axioms AxiomLang.hasType_checkClosedBounded
#print axioms AxiomLang.checkClosedBounded_none_iff
#print axioms AxiomLang.runClosedBounded_some
#print axioms AxiomLang.hasType_runClosedBounded
#print axioms AxiomLang.runClosedBounded_none_iff
#print axioms AxiomLang.Ty.size_pos
#print axioms AxiomLang.Raw.size_le_weight
#print axioms AxiomLang.Raw.maxNatLit_le_weight
#print axioms AxiomLang.Raw.lam_tySize_le_weight
#print axioms AxiomLang.checkClosedWeighted_some
#print axioms AxiomLang.hasType_checkClosedWeighted
#print axioms AxiomLang.checkClosedWeighted_none_iff
#print axioms AxiomLang.runClosedWeighted_some
#print axioms AxiomLang.hasType_runClosedWeighted
#print axioms AxiomLang.runClosedWeighted_none_iff
