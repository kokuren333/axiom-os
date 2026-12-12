import AxiomVM.VM
import AxiomProofs.GuestStackColumns
import AxiomProofs.ParserRoundTrip

open AxiomLang AxiomVM AxiomProofs.GuestStackColumns AxiomProofs.ParserRoundTrip AxiomProofs.ParserBits AxiomProofs.EndToEnd

/-! Lane 3 round 68: adversarial checks on lane 1 round 83's
    guest stack columns (`proofs/AxiomProofs/GuestStackColumns.lean`,
    commit `8920d53`, astra seq474 assignment) and round 82's
    round-trip (`proofs/AxiomProofs/ParserRoundTrip.lean`, commit
    `e9c3033`), against dot seq477's QEMU guest execution table.

    * R68-1 (NEW, executed): the round-83 pins run under maxStack
      8, but the session enforces maxStack 9
      (`src/AxiomVM/SessionEntry.lean`: 97, 100, 254). The pins
      therefore prove the per-stage stacks on a different machine
      than the session's. The bound is load-bearing, not
      decorative: D (max depth 3) runs to 10 under maxStack 3 and
      under the session's 9, but traps `stackOverflow` under
      maxStack 2. A pin that silently assumed a different bound
      would flip a passing column into a trap. Severity: minor --
      the columns themselves are right under either bound (depth 3
      < 8 and < 9), but the pin file never states which bound it
      assumes, and nothing ties its `8` to the session's `9`.
    * R68-2 (NEW, executed): `stackAt` silently accepts a stage
      index past the end of the code. `stackAt codeAdd 100` is
      `some [.int 10]` -- the final stack -- identical to
      `stackAt codeAdd 7`. The helper takes the first `k`
      instructions (`List.take k code`) with fuel `k`, so an
      out-of-range `k` degrades to "run everything" instead of
      failing. A stage pin therefore cannot fail on an
      out-of-range stage: `stackAt code 100` can never
      distinguish "after 100 instructions" from "after all
      instructions". Severity: minor -- the helper is test-only
      and every pin in round 83 uses in-range `k`, but the pin
      helper itself is weaker than it looks.
    * R68-3 (NEW, executed, host side only): host `add` is
      unbounded `Int` (`src/AxiomVM/VM.lean` `step`:
      `.int (a + b)`), while dot's guest uses bounded add
      ("上限付き整数加算", seq477 scope). The Lean/QEMU
      agreement is confined to literals 1-4, where bounded and
      unbounded add coincide by construction. At the boundary
      they must diverge: the host returns `2^63` for
      `(2^63 - 1) + 1`, past the i64 maximum, while the guest's
      bounded add must trap, wrap, or saturate -- and which one
      it does is unspecified in-repo and untestable here, because
      the trial ELF is not in the repo (ELF SHA-256
      `ad95cded…2716` is reported, the file itself is not).
      The overflow semantics of the two implementations are
      uncompared; the agreement claim is therefore scoped to
      small ints, not to `add` as such. Recorded as untested,
      not broken: the guest side cannot be executed from the
      repo, so no divergence is demonstrated, only the
      divergence-shaped hole.
    * NOT BROKEN (executed): the round-83 stack pins are
      genuinely computed, not restated literals. `stackAt`
      runs the compiled code on the existing `AxiomVM.exec`
      and the theorems are `by decide` over that execution;
      re-running `proofs/AxiomProofs/GuestStackColumns.lean`
      gives exit 0 with no warnings, and `#print axioms`
      confirms the claimed bounds (see verification below).
      The round-82 bundled D/D' theorems are likewise real
      pins (`by decide` over parse/infer/compile/encode/
      decode); the general `compile_encode_decode` lemma is
      openly a restatement of the repo theorem
      `decodeCode_encodeCode` (lane 1's own scope note), so
      its generality is inherited, not new -- noted, not an
      attack: the file does not hide this.
-/

namespace AxiomProofs.Round68GuestBounds

open AxiomLang AxiomVM

/-- D under the session's bound (9): runs to 10. -/
theorem r68_D_session_bound : run 9 7 [] codeAdd = .inl (.ok (.int 10)) := rfl

/-- D under the pin file's bound (8): runs to 10. -/
theorem r68_D_pin_bound : run 8 7 [] codeAdd = .inl (.ok (.int 10)) := rfl

/-- D under maxStack 3 (its exact max depth): still runs to 10. -/
theorem r68_D_exact_bound : run 3 7 [] codeAdd = .inl (.ok (.int 10)) := rfl

/-- D under maxStack 2 (one below its max depth): traps stackOverflow. -/
theorem r68_D_below_bound :
    run 2 7 [] codeAdd = .inl (.error Trap.stackOverflow) := rfl

/-- D' under the session's bound (9): runs to 10. -/
theorem r68_D'_session_bound : run 9 7 [] codeAdd' = .inl (.ok (.int 10)) := rfl

/-- D' under maxStack 2: traps stackOverflow. -/
theorem r68_D'_below_bound :
    run 2 7 [] codeAdd' = .inl (.error Trap.stackOverflow) := rfl

/-- A under the session's bound (9): runs to 7. -/
theorem r68_A_session_bound :
    run 9 13 [] [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
                 .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] =
      .inl (.ok (.int 7)) := rfl

/-- `stackAt` past the end of the code returns the final stack. -/
theorem r68_stackAt_past_end :
    stackAt codeAdd 100 = some [.int 10] := by decide

/-- `stackAt` one past the end is already the final stack. -/
theorem r68_stackAt_one_past_end :
    stackAt codeAdd 8 = some [.int 10] := by decide

/-- Host `add` is unbounded: (2^63 - 1) + 1 = 2^63, past i64 max. -/
theorem r68_host_add_unbounded :
    run 8 3 [] [.pushInt 9223372036854775807, .pushInt 1, .add] =
      .inl (.ok (.int 9223372036854775808)) := rfl

/-- A huge literal is accepted by the host with no literal bound check. -/
theorem r68_host_huge_literal :
    run 8 1 [] [.pushInt 9223372036854775807] =
      .inl (.ok (.int 9223372036854775807)) := rfl

#print axioms r68_D_session_bound
#print axioms r68_D_below_bound
#print axioms r68_stackAt_past_end
#print axioms r68_host_add_unbounded

end AxiomProofs.Round68GuestBounds
