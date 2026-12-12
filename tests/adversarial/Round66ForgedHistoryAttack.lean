import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM

open AxiomVM AxiomVM.Kernel

/-! Lane 3 round 66: adversarial checks on lane 2 round 66's
    R64-3 resume-entry shape guard (`src/AxiomVM/SessionEntry.lean`,
    commit `68759f0`) and execution receipts for lane 4 research
    (106)/(107) (commits `404f3f7` / `265a8cd` + addendum `2a2f86a`).

    * R66-1 (NEW, executed): the guard is provenance-blind by
      type. `resumeHistoryCheck : List Partial → ResumeVerdict`
      takes no session id, no code binding, no signature -- only
      the history list itself. A fabricated all-`.suspended`
      history for a session that actually terminated `.done` is
      accepted: the genuine terminal history is refused, but the
      forged replacement (same stack, same `used` count, code that
      was never compiled and would trap at runtime) is accepted.
      The guard cannot tell a genuine suspension from a forgery.
      This is the executable form of research (107) §3's
      "shape is not provenance", and the same principle as R65-5
      (astra seq450 shape() cannot detect a 46 -> 48 relabel).
    * R66-2 (NEW, executed): the guard is tag-only and
      payload-blind. A `.suspended` entry carries arbitrary code
      and an unbounded stack (`Partial.suspended (code :
      List Instr) (stack : List Value) (used : Nat)`); the guard
      reads only the constructor tag. A suspended entry whose
      stack is 20 deep -- more than twice the session `maxStack`
      9 used by `sessionSpawn` / `sessionBoot` -- is accepted, as
      is one whose code loads an unbound slot (`.load 999`) and
      was never compiled.
    * R66-3 (NEW, executed): cross-entry consistency is
      unchecked. A history whose `used` counters decrease
      (100 then 3), whose code differs per entry, and whose
      stacks do not continue from one entry to the next is
      accepted. The guard checks each entry's tag in isolation;
      continuity across suspensions is outside its scope (and
      outside any current model -- the resume path that would
      consume the guard does not exist yet).
    * NOT BROKEN (attack failed): constructor completeness.
      `Partial` has exactly three constructors (`.done` /
      `.suspended` / `.trapped`, `src/AxiomVM/Kernel.lean:292-296`),
      so no fourth outcome can be smuggled past the tag check,
      and the guard refuses a terminal entry anywhere in the
      history (lane 2's theorems; `tests/SessionResumeHistory.lean`
      re-run exit 0 this round). The R64-3 contrast pair stays
      refused at the entry. What is missing is provenance and
      payload binding, not tag coverage.
    * R65-6 STILL OPEN: the guard still has no caller outside
      `SessionEntry.lean` itself (grep over `src/` / `proofs/` /
      `tests/` this round) -- it guards an entry no resume path
      consumes. The empty history is accepted by lane 2's own
      theorem `resumeHistoryCheck_accepted_empty`: resuming
      with no evidence of any prior suspension passes the guard.

    Scope: none of R66-1..R66-3 is a soundness break or a Proof
    Gate bypass. They are scope limits of a tag-only entry
    guard, recorded so a future resume path does not mistake
    "passed the shape guard" for "this history is genuine, was
    produced by this session, and restores consistently". -/

/-- R66-1: a fabricated suspended entry whose code was never
    compiled (`.load 999` -- unbound slot) is accepted. -/
theorem r66_forged_uncompiled_code_accepted :
    resumeHistoryCheck [.suspended [.load 999] [] 0] = .accepted := by
  decide

/-- R66-1: the genuine terminal history of a finished session is
    refused (lane 2's pin, restated), while the forged
    all-suspended replacement -- same stack, same `used` count,
    code that traps at runtime (`[.pushInt 1, .add]` underflows,
    R65-3) -- is accepted. Same session, same stack, same count:
    the guard cannot tell which history is genuine. -/
theorem r66_genuine_done_history_refused :
    resumeHistoryCheck [.done [.int 7] 5] = .refusedBadHistory := by
  decide

theorem r66_forged_done_session_accepted :
    resumeHistoryCheck [.suspended [.pushInt 1, .add] [.int 7] 5]
      = .accepted := by
  decide

/-- R66-2: a suspended entry with a 20-deep stack -- more than
    twice the session `maxStack` 9 -- is accepted. The stack
    length is unbounded in the `Partial` type. -/
theorem r66_oversized_stack_accepted :
    resumeHistoryCheck [.suspended [] (List.replicate 20 (.int 0)) 0]
      = .accepted := by
  decide

/-- R66-3: a history with decreasing `used` counters (100 then 3),
    different code per entry, and non-continuing stacks is
    accepted. No continuity across suspensions is checked. -/
theorem r66_inconsistent_history_accepted :
    resumeHistoryCheck
      [.suspended [.pushInt 1] [] 100,
       .suspended [.pushInt 2] [.int 5] 3] = .accepted := by
  decide

/-- Empty history is accepted (lane 2's own theorem, cited not
    re-proved): resuming with no evidence of any prior suspension
    passes the guard. -/
example : resumeHistoryCheck [] = .accepted :=
  resumeHistoryCheck_accepted_empty

#print axioms r66_forged_uncompiled_code_accepted
#print axioms r66_genuine_done_history_refused
#print axioms r66_forged_done_session_accepted
#print axioms r66_oversized_stack_accepted
#print axioms r66_inconsistent_history_accepted
