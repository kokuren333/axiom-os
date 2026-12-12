import AxiomVM.VM
import AxiomVM.Kernel
import AxiomVM.SessionEntry
import AxiomProofs.EndToEnd

open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd

/-! Lane 3 round 69: adversarial checks on lane 2 round 69
    (`tests/StackTrace.lean` + `tests/HeldContinuation.lean`,
    commit `3170e86`, astra seq474 assignment).

    The two lane-2 files are test-level and not importable as
    modules, so the definitions probed here are verbatim copies
    of theirs (cited below); the originals were re-run exit 0
    as receipts (see the round-69 post).

    * R69-1 (NEW, executed): the held continuation is replayable.
      `resumeHeld` returns a `Partial`, never an updated
      `HeldContinuation`; nothing in the API records that a
      continuation was consumed, and `resumePresented` acceptance
      is a pure predicate on `(held, hist)`. The same held
      history is therefore accepted on every presentation, and
      the same held continuation re-runs its remaining code to
      the same `.done` every time -- the `used` count never
      advances in the held value itself. For the pure stack code
      in the minimal example this is harmless (re-running is
      idempotent), so this is NOT a break of the stated pins;
      it is a missing single-use guarantee, and the file's scope
      note does not list replay/single-use among its limitations
      (it lists no signature/session/code binding and no
      persistent process). The moment the remaining code has an
      observable effect (send/spawn -- the direction the VM is
      growing, cf. R63-2), replay double-executes it. Severity:
      minor, design gap in the minimal example.
    * R69-2 (NEW, executed): the held continuation does not
      record the maxStack it was suspended under, and
      `resumeHeld` accepts any maxStack. The prose claim
      "resumes to exactly the uninterrupted run" therefore holds
      only when the resume bound agrees with the hold bound.
      Counterexample (decide/rfl): `resumeHeld 1 heldD` traps
      `.stackOverflow` with used 4, while the uninterrupted run
      `execPartial 1 [] 7 codeAdd []` traps with used 2 -- the
      same program under the same bound traps at a different
      instruction with a different count, because the held stack
      `[.int 3]` was built under the laxer bound 20 and the
      resume under the stricter bound 1 traps on the very first
      remaining instruction. Controls: under bounds 3 and 20
      resume and uninterrupted run agree exactly. Severity:
      minor -- the file's pin fixes maxStack 20 on both sides,
      so the pin itself is true; the gap is that nothing ties
      the resume bound to the hold bound.
    * R69-3 (NEW, executed): the stack trace is all-or-nothing.
      `traceStacks` returns `none` if ANY step traps, so a
      trapping program leaves no trace at all -- the 4-entry
      prefix trace of D under maxStack 2 is computable, but the
      full call returns `none`, and the trap kind is discarded
      (`.error _ => none`). The trace therefore cannot attest
      where a guest execution trapped or what the stack was --
      exactly the case where a trace is most needed for the
      guest/host comparison astra asked for (distinguish
      "decoded the whole program before executing" from
      "executed while reading", and mid-instruction truncation,
      astra seq483). Sub-point: the "agrees with run" pin
      compares a trace under maxStack 20 with `run 8 7` under
      maxStack 8 -- different bounds. A 10-deep program traces
      fine under 20 and traps under run's 8, so the "same
      execution" reading is demonstrated only where the bound
      does not bind. Severity: minor -- the trace file states
      its host-only scope honestly; the gap is that the trace
      is useless precisely on trapping programs.
    * R69-4 (NEW, executed): the trace is environment-blind.
      `traceStacks` always passes env `[]` to `step`, so any
      program containing `.load` traces to `none` -- including
      compiled programs, since `compile` emits `.load x.index`
      for first-order variables (`src/AxiomVM/VM.lean`:550-551).
      The trace therefore only covers load-free code; D/D' and
      (1+2)+(3+3) happen to be load-free. Severity: minor.

    NOT broken: the lane-2 pins themselves re-run exit 0
    (receipts below); `resumeHeld 20 heldD =
    execPartial 20 [] 7 codeAdd []` holds; the D/D' traces match
    astra's checkpoints; the file's stated scope (host-side only,
    no guest execution, no Proof Gate in the guest) is honest.
    -/

/-- Verbatim copy of `traceStacksAux` from `tests/StackTrace.lean`
    @ 3170e86 (probed here because test files are not modules). -/
def traceStacksAuxR69 (maxStack : Nat) :
    List Instr → List Value → List (List Value) → Option (List (List Value))
  | [], _, acc => some acc.reverse
  | i :: rest, s, acc =>
      match step maxStack [] i s with
      | .error _ => none
      | .ok s' => traceStacksAuxR69 maxStack rest s' (s' :: acc)

/-- Verbatim copy of `traceStacks` from `tests/StackTrace.lean`
    @ 3170e86. -/
def traceStacksR69 (maxStack : Nat) (code : List Instr) :
    Option (List (List Value)) :=
  traceStacksAuxR69 maxStack code [] []

/-- Verbatim copy of `HeldContinuation` from
    `tests/HeldContinuation.lean` @ 3170e86. -/
structure HeldContinuationR69 where
  code : List Instr
  stack : List Value
  used : Nat
deriving DecidableEq, Repr

/-- Verbatim copy of `holdAfterQuantum` from
    `tests/HeldContinuation.lean` @ 3170e86. -/
def holdAfterQuantumR69 (maxStack : Nat) (code : List Instr)
    (quantum : Nat) : Option HeldContinuationR69 :=
  match execPartial maxStack [] quantum code [] with
  | .suspended c s u => some ⟨c, s, u⟩
  | _ => none

/-- Verbatim copy of `resumeHeld` from
    `tests/HeldContinuation.lean` @ 3170e86. -/
def resumeHeldR69 (maxStack : Nat) (held : HeldContinuationR69) : Partial :=
  match execPartial maxStack [] held.code.length held.code held.stack with
  | .done s u => .done s (held.used + u)
  | .suspended c s u => .suspended c s (held.used + u)
  | .trapped t u => .trapped t (held.used + u)

/-- Verbatim copy of `HeldVerdict` from
    `tests/HeldContinuation.lean` @ 3170e86. -/
inductive HeldVerdictR69 where
  | accepted
  | refusedBadShape
  | refusedNotHeld
deriving DecidableEq, Repr

/-- Verbatim copy of `resumePresented` from
    `tests/HeldContinuation.lean` @ 3170e86. `resumeHistoryCheck`
    is the repo's own (`AxiomVM.SessionEntry`, namespace
    `AxiomVM.Kernel`); only the R69-suffixed wrappers here are
    copies. -/
def resumePresentedR69 (held : HeldContinuationR69) (hist : List Partial) :
    HeldVerdictR69 :=
  match resumeHistoryCheck hist with
  | .refusedBadHistory => .refusedBadShape
  | .accepted =>
      match hist with
      | [.suspended c s u] =>
          if c = held.code ∧ s = held.stack ∧ u = held.used then
            .accepted
          else
            .refusedNotHeld
      | _ => .refusedNotHeld

/-- Verbatim copy of `heldD` from `tests/HeldContinuation.lean`
    @ 3170e86. -/
def heldDR69 : HeldContinuationR69 :=
  ⟨[.pushInt 3, .pushInt 4, .add, .add], [.int 3], 3⟩

/-- Control: the copy holds D exactly as lane 2's file does. -/
example : holdAfterQuantumR69 20 codeAdd 3 = some heldDR69 := by decide

/-- Control: resume under the hold bound agrees with the
    uninterrupted run (lane 2's pin, restated on the copy). -/
example : resumeHeldR69 20 heldDR69 = execPartial 20 [] 7 codeAdd [] := rfl

/-- Control: agreement also holds under maxStack 3. -/
example : resumeHeldR69 3 heldDR69 = execPartial 3 [] 7 codeAdd [] := rfl

/-- R69-1: replay. Resuming the held continuation finishes D,
    AND the very same history is still accepted afterwards:
    acceptance is a pure predicate on `(held, hist)` with no
    consumption state, so the same continuation can be resumed
    -- and the same history presented -- again, to the same
    `.done [.int 10] 7`. `resumeHeld` returns a `Partial`,
    never an updated `HeldContinuation`; the held value's
    `used` field never advances. -/
theorem r69_1_replay_accepted_after_resume :
    resumeHeldR69 20 heldDR69 = .done [.int 10] 7 ∧
    resumePresentedR69 heldDR69
        [.suspended heldDR69.code heldDR69.stack heldDR69.used] =
      .accepted := ⟨rfl, by decide⟩

/-- R69-2: cross-bound resume diverges from the uninterrupted
    run. Under maxStack 1 the uninterrupted run traps on the
    2nd instruction (used 2), while the resume -- whose held
    stack was built under bound 20 -- traps on the 1st remaining
    instruction (used 3 + 1 = 4). -/
theorem r69_2_cross_bound_diverges :
    resumeHeldR69 1 heldDR69 = .trapped .stackOverflow 4 ∧
    execPartial 1 [] 7 codeAdd [] = .trapped .stackOverflow 2 ∧
    resumeHeldR69 1 heldDR69 ≠ execPartial 1 [] 7 codeAdd [] := by
  refine ⟨rfl, rfl, ?_⟩
  rw [show resumeHeldR69 1 heldDR69 = .trapped .stackOverflow 4 from rfl,
      show execPartial 1 [] 7 codeAdd [] = .trapped .stackOverflow 2 from rfl]
  simp

/-- R69-3: the trace is all-or-nothing. D traps under maxStack 2,
    so the whole trace is `none` -- even though the 4-instruction
    prefix trace exists and is computable. -/
theorem r69_3_trace_lost_on_trap :
    traceStacksR69 2 codeAdd = none ∧
    traceStacksAuxR69 2 [.pushInt 1, .pushInt 2, .add, .pushInt 3] [] [] =
      some [[.int 1], [.int 2, .int 1], [.int 3], [.int 3, .int 3]] := by
  refine ⟨by decide, by decide⟩

/-- A program 10 deep: traces fine under maxStack 20, traps under
    the `run 8 7` bound of lane 2's "agrees with run" pin. The
    pin's two sides use different bounds; agreement is shown only
    where the bound does not bind. -/
def codeDeep10R69 : List Instr :=
  List.replicate 10 (.pushInt 1) ++ List.replicate 9 .add

theorem r69_3_bound_mismatch :
    (traceStacksR69 20 codeDeep10R69).isSome = true ∧
    run 8 19 [] codeDeep10R69 = .inl (.error .stackOverflow) := by
  refine ⟨by decide, by rfl⟩

/-- R69-4: `compile` emits `.load` for first-order variables,
    but the trace always runs with env `[]`, so any load
    traces to `none`. -/
theorem r69_4_trace_env_blind :
    compile (.var .zero : Expr [.int] .int) = some [.load 0] ∧
    traceStacksR69 20 [.pushInt 1, .load 0] = none ∧
    traceStacksR69 20 [.load 0] = none := by
  refine ⟨by decide, by decide, by decide⟩

#print axioms r69_1_replay_accepted_after_resume
#print axioms r69_2_cross_bound_diverges
#print axioms r69_3_trace_lost_on_trap
#print axioms r69_3_bound_mismatch
#print axioms r69_4_trace_env_blind
