import AxiomVM.VM

/-!
# Depth-counted stack VM (M2 candidate, astra seq 158)

The current `step` (`AxiomVM.VM`) checks `s.length < maxStack` on every
push/load.  `List.length` walks the spine, so one push costs O(depth):
thread 11 seq 148 (R28-1) confirmed the length-check work ratio between
a deep and a shallow program of the same instruction count is 500x, and
astra seq 158 cites a host measurement (bac20768) of ~65x wall-clock
(9.971 ms deep vs 0.154 ms shallow, N=4096, same 8191 instructions).

This module is the depth-preserving candidate: the same instruction
set over a stack that caches its depth, so the bound check is O(1).
It is a *candidate*, kept separate from the specified entry points:

- `exec` / `execPartial` / `runBudget` in `AxiomVM.VM` / `AxiomVM.Kernel`
  stay the specified entry points.  Nothing here changes them, the
  capability model, the verifier, or any trust boundary.
- `execD` is proved to return exactly the same stack (as a list),
  fuel, trap and out-of-fuel outcomes as `exec` on every well-formed
  starting stack, so result-level theorems about `exec` transfer by
  rewriting with `execD_toOutcome`, with a `WF` side condition at
  each occurrence.  Theorems about `execPartial` or queue state do
  not transfer from this equation alone (lane 3 round 39, R39-4).
- The candidate does NOT yet cover `execPartial` (tick/suspend path)
  or the kernel queues; that migration, and any entry-point switch,
  stays a separate decision (astra seq 158: formal entry change on
  hold; lane 5 owns the migration comparison, lane 6 reproduces the
  measurement).

Design notes (what the candidate keeps, and what it costs):

- The invariant is `DStack.WF`: `depth = vals.length`.  It is
  established by `DStack.ofList` and preserved by every `stepD`
  outcome; a mismatch between the cached depth and the real length
  would be a soundness-class bug (a push past `maxStack` would pass
  the check), so the invariant is proved, not assumed.  The
  constructor is `private`: outside this module a `DStack` can only
  be built by `DStack.ofList`, which recomputes the depth from the
  real length (lane 3 round 39, R39-3).  An untested saved depth is
  never trusted: external restore rebuilds from the real length,
  internal interrupt may keep the depth with its `WF` evidence
  (astra seq 213).
- Depth is adjusted arithmetically per instruction (+1 push/load,
  -1 binary arithmetic/comparison, -2 `select`); no length is ever
  recomputed.  `List.length` appears nowhere in `stepD` / `execD`.
- The candidate keeps the same `maxStack` bound, the same traps, the
  same fuel accounting (one unit per instruction), and the same
  failure modes.  It changes no semantics, only the cost model of
  the bound check: push/load goes from O(depth) to O(1).
-/

namespace AxiomVM

/-- A value stack with its depth cached.  `WF` is the invariant that
    the cache agrees with the real length; every result below is
    stated for well-formed stacks only.  The constructor is private
    (R39-3): only `DStack.ofList` builds a `DStack` outside this
    module, so no caller can forge a depth that disagrees with the
    real length. -/
structure DStack where
  private mk ::
  vals : List Value
  depth : Nat
deriving DecidableEq, Repr

/-- The cached depth equals the real length of the value list. -/
def DStack.WF (d : DStack) : Prop := d.depth = d.vals.length

/-- Build a well-formed counted stack from a plain list. -/
def DStack.ofList (s : List Value) : DStack := ⟨s, s.length⟩

theorem DStack.ofList_wf (s : List Value) : (DStack.ofList s).WF := rfl

theorem DStack.ofList_vals (s : List Value) : (DStack.ofList s).vals = s := rfl

/-- One instruction step over a counted stack.  Mirrors `step`
    (`AxiomVM.VM`) instruction for instruction, but the bound check
    reads the cached `depth` instead of recomputing `List.length`,
    and the depth is updated arithmetically. -/
def stepD (maxStack : Nat) (env : List Value) :
    Instr → DStack → Except Trap DStack
  | .pushNat n, d =>
      if d.depth < maxStack then .ok ⟨.nat n :: d.vals, d.depth + 1⟩
      else .error .stackOverflow
  | .pushInt n, d =>
      if d.depth < maxStack then .ok ⟨.int n :: d.vals, d.depth + 1⟩
      else .error .stackOverflow
  | .pushBool b, d =>
      if d.depth < maxStack then .ok ⟨.bool b :: d.vals, d.depth + 1⟩
      else .error .stackOverflow
  | .load i, d =>
      match env[i]? with
      | none => .error .unboundVar
      | some v =>
          if d.depth < maxStack then .ok ⟨v :: d.vals, d.depth + 1⟩
          else .error .stackOverflow
  | .add, ⟨.int b :: .int a :: s, dep⟩ =>
      .ok ⟨.int (a + b) :: s, dep - 1⟩
  | .sub, ⟨.int b :: .int a :: s, dep⟩ =>
      .ok ⟨.int (a - b) :: s, dep - 1⟩
  | .mul, ⟨.int b :: .int a :: s, dep⟩ =>
      .ok ⟨.int (a * b) :: s, dep - 1⟩
  | .lt, ⟨.int b :: .int a :: s, dep⟩ =>
      .ok ⟨.bool (decide (a < b)) :: s, dep - 1⟩
  | .eqNat, ⟨.nat b :: .nat a :: s, dep⟩ =>
      .ok ⟨.bool (decide (a = b)) :: s, dep - 1⟩
  | .select, ⟨ve :: vt :: .bool c :: s, dep⟩ =>
      .ok ⟨(if c then vt else ve) :: s, dep - 2⟩
  | .add, ⟨_ :: _ :: _, _⟩ => .error .typeMismatch
  | .sub, ⟨_ :: _ :: _, _⟩ => .error .typeMismatch
  | .mul, ⟨_ :: _ :: _, _⟩ => .error .typeMismatch
  | .lt, ⟨_ :: _ :: _, _⟩ => .error .typeMismatch
  | .eqNat, ⟨_ :: _ :: _, _⟩ => .error .typeMismatch
  | .select, ⟨_ :: _ :: _ :: _, _⟩ => .error .typeMismatch
  | _, _ => .error .stackUnderflow

/-- A counted step agrees with `step` on the underlying lists (both
    success and failure), and a successful result stays well-formed.
    Stated via `Except.map` so one case analysis covers both sides. -/
theorem stepD_agree {maxStack : Nat} {env : List Value} {i : Instr}
    {d : DStack} (hwf : d.WF) :
    (stepD maxStack env i d).map DStack.vals
      = step maxStack env i d.vals
    ∧ ∀ d', stepD maxStack env i d = .ok d' → d'.WF := by
  obtain ⟨s, dep⟩ := d
  simp only [DStack.WF] at hwf
  cases i with
  | pushNat n =>
      simp only [stepD, step, hwf]
      by_cases hc : s.length < maxStack <;> simp [hc, Except.map, DStack.WF]
  | pushInt n =>
      simp only [stepD, step, hwf]
      by_cases hc : s.length < maxStack <;> simp [hc, Except.map, DStack.WF]
  | pushBool b =>
      simp only [stepD, step, hwf]
      by_cases hc : s.length < maxStack <;> simp [hc, Except.map, DStack.WF]
  | load j =>
      cases he : env[j]? with
      | none => simp [stepD, step, he, Except.map]
      | some v =>
          simp only [stepD, step, he, hwf]
          by_cases hc : s.length < maxStack <;> simp [hc, Except.map, DStack.WF]
  | add =>
      cases s with
      | nil => simp [stepD, step, Except.map]
      | cons x xs =>
          cases xs with
          | nil => simp [stepD, step, Except.map]
          | cons y ys =>
              cases x <;> cases y <;> simp [stepD, step, hwf, Except.map, DStack.WF] <;> omega
  | sub =>
      cases s with
      | nil => simp [stepD, step, Except.map]
      | cons x xs =>
          cases xs with
          | nil => simp [stepD, step, Except.map]
          | cons y ys =>
              cases x <;> cases y <;> simp [stepD, step, hwf, Except.map, DStack.WF] <;> omega
  | mul =>
      cases s with
      | nil => simp [stepD, step, Except.map]
      | cons x xs =>
          cases xs with
          | nil => simp [stepD, step, Except.map]
          | cons y ys =>
              cases x <;> cases y <;> simp [stepD, step, hwf, Except.map, DStack.WF] <;> omega
  | lt =>
      cases s with
      | nil => simp [stepD, step, Except.map]
      | cons x xs =>
          cases xs with
          | nil => simp [stepD, step, Except.map]
          | cons y ys =>
              cases x <;> cases y <;> simp [stepD, step, hwf, Except.map, DStack.WF] <;> omega
  | eqNat =>
      cases s with
      | nil => simp [stepD, step, Except.map]
      | cons x xs =>
          cases xs with
          | nil => simp [stepD, step, Except.map]
          | cons y ys =>
              cases x <;> cases y <;> simp [stepD, step, hwf, Except.map, DStack.WF] <;> omega
  | select =>
      cases s with
      | nil => simp [stepD, step, Except.map]
      | cons x xs =>
          cases xs with
          | nil => simp [stepD, step, Except.map]
          | cons y ys =>
              cases ys with
              | nil => simp [stepD, step, Except.map]
              | cons z zs =>
                  cases x <;> cases y <;> cases z <;>
                    simp [stepD, step, hwf, Except.map, DStack.WF] <;> omega

/-- Execution outcome over a counted stack, mirroring `Outcome`. -/
inductive OutcomeD where
  | cont (stack : DStack) (fuel : Nat)
  | trap (t : Trap)
  | outOfFuel
deriving DecidableEq, Repr

/-- Forget the cached depth, back to a plain `Outcome`. -/
def OutcomeD.toOutcome : OutcomeD → Outcome
  | .cont d f => .cont d.vals f
  | .trap t => .trap t
  | .outOfFuel => .outOfFuel

/-- Execute code with a step bound (`fuel`) and stack bound
    (`maxStack`) over a counted stack.  Mirrors `exec`. -/
def execD (maxStack : Nat) (env : List Value) :
    Nat → List Instr → DStack → OutcomeD
  | fuel, [], d => .cont d fuel
  | 0, _ :: _, _ => .outOfFuel
  | fuel + 1, i :: code, d =>
      match stepD maxStack env i d with
      | .error t => .trap t
      | .ok d' => execD maxStack env fuel code d'

/-- The counted execution returns exactly what `exec` returns, with
    the same stack (as a list) and the same remaining fuel. -/
theorem execD_toOutcome {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (d : DStack), d.WF →
    (execD maxStack env fuel code d).toOutcome
      = exec maxStack env fuel code d.vals := by
  intro fuel
  induction fuel with
  | zero =>
      intro code d hwf
      cases code with
      | nil => rfl
      | cons _ _ => rfl
  | succ fuel ih =>
      intro code d hwf
      cases code with
      | nil => rfl
      | cons i code =>
          simp only [execD, exec]
          have hagree := (stepD_agree (maxStack := maxStack) (env := env) (i := i) (d := d) hwf).1
          cases hstep : stepD maxStack env i d with
          | error t =>
              simp only [OutcomeD.toOutcome]
              rw [← hagree, hstep]; rfl
          | ok d' =>
              have hwf' := (stepD_agree (maxStack := maxStack) (env := env) (i := i) (d := d) hwf).2 d' hstep
              simp only [OutcomeD.toOutcome]
              rw [← hagree, hstep]
              simp only [Except.map]
              exact ih code d' hwf'

/-- The counted execution keeps its stack well-formed whenever it
    runs to completion. -/
theorem execD_wf {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (d d' : DStack) (fuel' : Nat),
    d.WF →
    execD maxStack env fuel code d = .cont d' fuel' →
    d'.WF := by
  intro fuel
  induction fuel with
  | zero =>
      intro code d d' fuel' hwf h
      cases code with
      | nil =>
          simp only [execD] at h
          cases h; exact hwf
      | cons _ _ => simp [execD] at h
  | succ fuel ih =>
      intro code d d' fuel' hwf h
      cases code with
      | nil =>
          simp only [execD] at h
          cases h; exact hwf
      | cons i code =>
          simp only [execD] at h
          cases hstep : stepD maxStack env i d with
          | error _ => simp [hstep] at h
          | ok d'' =>
              simp only [hstep] at h
              have hwf'' := (stepD_agree (maxStack := maxStack) (env := env) (i := i) (d := d) hwf).2 d'' hstep
              exact ih code d'' d' fuel' hwf'' h


/-- A continuing counted execution never exceeds `maxStack` (cached
    depth), transferred from `exec_stack_bound` via the agreement. -/
theorem execD_stack_bound {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (d d' : DStack) (fuel' : Nat),
    d.WF → d.depth ≤ maxStack →
    execD maxStack env fuel code d = .cont d' fuel' →
    d'.depth ≤ maxStack := by
  intro fuel code d d' fuel' hwf hle h
  have hcont : (execD maxStack env fuel code d).toOutcome
      = .cont d'.vals fuel' := by rw [h]; rfl
  rw [execD_toOutcome fuel code d hwf] at hcont
  have hle' : d.vals.length ≤ maxStack := by
    simp only [DStack.WF] at hwf; rw [← hwf]; exact hle
  have hbound := exec_stack_bound maxStack env fuel code d.vals d'.vals
    fuel' hle' hcont
  have hwf' : d'.WF := execD_wf fuel code d d' fuel' hwf h
  simp only [DStack.WF] at hwf'
  rw [hwf']; exact hbound

end AxiomVM
