import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry

/-! Lane 3 round 72: receiver-side weight vs stack-depth disconnect
    (astra t29, SOURCES "004 統合実験", Muse assignment: cross-check
    the weight formula for the small-integer part of the same tree
    from the Lean implementation, with value and shape variants
    beyond the 7-term / 8-term contrast).

    R72-1 (executed): the product receiver entry `sessionBootRawAt`
    admits a program whose `budget` stack slack exceeds the session
    `maxStack` 9, and the guest then traps with `stackOverflow` at
    runtime. Admission (weight) does not evaluate `budget` at all,
    even though `budget` is documented as "the function a Proof Gate
    evaluates before admitting a program" (`src/AxiomVM/VM.lean`,
    `budget`). The proved connection `weighted_gate_to_select_vm`
    bounds only the FUEL part of the pair by the gate weight; its own
    docstring concedes "a smaller `maxStack` may trap (R18-2)" — and
    the shipped entry is exactly that smaller-maxStack receiver:
    no admission path (`sessionBootRawAt`, `sessionBootRaw`,
    `sessionBoot`, `restoreCheck`) calls `budget` or `stackDepth`
    (grep, 0 refs in `src/AxiomVM/SessionEntry.lean`,
    `BootSession.lean`, `Restore.lean`).

    Minimal pair, both weight 19 (cap 20 admits both), both 19
    instructions, both the same bit length: ten `.litInt 0` added
    left-nested vs right-nested. Weight is shape-insensitive for
    `.add` (sum + 1 per node); `stackDepth` is shape-sensitive
    (`max da (db + 1)`): left 2, right 10. The left tree runs to 0;
    the right tree traps with `stackOverflow` (its 10th push needs
    stack length 9 < 9, which fails). A balanced 10-zero tree
    (weight 19, stackDepth 4) runs, completing the shape table.

    The value direction shows the same disconnect from the other
    side: seven `.litInt 2` weigh 27 (refused at cap 20) while seven
    `.litInt 1` weigh 20 (admitted), although both have stackDepth 2
    and 13 instructions; the bits move only 73 to 80 (one extra bit
    per literal), so the refusal is driven by literal values, not by
    any compiled-cost cliff at the cap boundary. Weight is neither
    an upper bound on stack depth nor a function of compiled cost;
    it is a submission-size measure only, exactly as its own
    docstring says ("Weight is still *not* an evaluation-cost
    budget"). The finding is therefore not a contradiction of a
    proved theorem — it is the admission gap R18-2 already names
    in principle, now made concrete at the product boot entry with
    astra's value/shape contrast, plus a false comment: `artifactState` (`src/AxiomVM/SessionEntry.lean`)
    justifies `maxStack` 9 with "(max live stack 2)" for "the
    interleaved compile output", which is false for right-nested
    input (stackDepth 10). That comment is lane 2's file; reported
    here, not fixed here.

    Not a spec-weakening proposal: no admission rule is changed by
    this file. The fix direction (evaluate `budget` at admission,
    or bound `stackDepth` by the session maxStack) is lane 2's
    scope; R72-1 stays open as unverified item 81.

    Scope: host-side Lean checks only (Lean 4.36.0). The QEMU side
    is untouched (test ELF not in repo, R68-3). No verifier or
    trust-boundary change. No new axiom: pins are `decide`, the
    summary theorem at most `[propext, Classical.choice,
    Quot.sound]` (checked below).
-/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- Ten `.litInt 0`, left-nested: `((((0+0)+0)+0)+0)+0)+0)+0)+0)+0`. -/
def zeros10L : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add
    (.litInt 0) (.litInt 0)) (.litInt 0)) (.litInt 0)) (.litInt 0))
    (.litInt 0)) (.litInt 0)) (.litInt 0)) (.litInt 0)) (.litInt 0)

/-- Ten `.litInt 0`, right-nested: `0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))`. -/
def zeros10R : Raw :=
  .add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0)
    (.add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0) (.add (.litInt 0)
    (.add (.litInt 0) (.litInt 0)))))))))

/-- Ten `.litInt 0`, balanced: `((p+p)+(p+p))+p` with `p = 0+0`. -/
def zeros10B : Raw :=
  .add (.add (.add (.add (.litInt 0) (.litInt 0)) (.add (.litInt 0) (.litInt 0)))
    (.add (.add (.litInt 0) (.litInt 0)) (.add (.litInt 0) (.litInt 0))))
    (.add (.litInt 0) (.litInt 0))

/-- Seven `.litInt 2`, left-nested (value variant of lane 2's A). -/
def twos7 : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 2) (.litInt 2))
    (.litInt 2)) (.litInt 2)) (.litInt 2)) (.litInt 2)) (.litInt 2)

/-- Seven `.litInt 1`, left-nested (lane 2's A, for the value table). -/
def ones7 : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- Shape is invisible to weight: all three 10-zero trees weigh 19. -/
example : Raw.weight zeros10L = 19 := by decide
example : Raw.weight zeros10R = 19 := by decide
example : Raw.weight zeros10B = 19 := by decide

/-- Value is visible to weight: seven 2s weigh 27, seven 1s weigh 20. -/
example : Raw.weight twos7 = 27 := by decide
example : Raw.weight ones7 = 20 := by decide

/-- But `stackDepth` (via the gate-elaborated `Expr`) sees shape and
    not value: left 2, right 10, balanced 4; both 7-term trees 2. -/
example : ((checkClosedWeighted 20 .int zeros10L).bind fun e => stackDepth e)
    = some 2 := by decide
example : ((checkClosedWeighted 20 .int zeros10R).bind fun e => stackDepth e)
    = some 10 := by decide
example : ((checkClosedWeighted 20 .int zeros10B).bind fun e => stackDepth e)
    = some 4 := by decide
example : ((checkClosedWeighted 20 .int ones7).bind fun e => stackDepth e)
    = some 2 := by decide
example : ((checkClosedWeighted 27 .int twos7).bind fun e => stackDepth e)
    = some 2 := by decide

/-- The `budget` pair (fuel, stack slack) for the same trees: fuel is
    the same 19 for all three shapes; only the stack slack differs. -/
example : ((checkClosedWeighted 20 .int zeros10L).bind fun e => budget e)
    = some (19, 2) := by decide
example : ((checkClosedWeighted 20 .int zeros10R).bind fun e => budget e)
    = some (19, 10) := by decide
example : ((checkClosedWeighted 20 .int zeros10B).bind fun e => budget e)
    = some (19, 4) := by decide

/-- Compiled cost is shape-blind here: all three 10-zero trees
    compile to 19 instructions of the same 96-bit length. The value
    variant moves bits only slightly (73 vs 80) for a 7-weight gap. -/
example : ((checkClosedWeighted 20 .int zeros10L).bind compile).map List.length
    = some 19 := by decide
example : ((checkClosedWeighted 20 .int zeros10R).bind compile).map List.length
    = some 19 := by decide
example : ((checkClosedWeighted 20 .int zeros10B).bind compile).map List.length
    = some 19 := by decide
example : ((checkClosedWeighted 20 .int zeros10L).bind compile).bind
    (fun code => some (encodeCode code).length)
    = ((checkClosedWeighted 20 .int zeros10R).bind compile).bind
    (fun code => some (encodeCode code).length) := by decide
example : ((checkClosedWeighted 20 .int ones7).bind compile).map List.length
    = some 13 := by decide
example : ((checkClosedWeighted 27 .int twos7).bind compile).map List.length
    = some 13 := by decide
example : ((checkClosedWeighted 20 .int ones7).bind compile).bind
    (fun code => some (encodeCode code).length) = some 73 := by decide
example : ((checkClosedWeighted 27 .int twos7).bind compile).bind
    (fun code => some (encodeCode code).length) = some 80 := by decide

/-- The receiver admits all three 10-zero trees at cap 20 (weight 19);
    it refuses the 7-twos tree at cap 20 (weight 27) but admits it
    at cap 27. -/
example : (sessionBootRawAt 20 zeros10L).isSome = true := by decide
example : (sessionBootRawAt 20 zeros10R).isSome = true := by decide
example : (sessionBootRawAt 20 zeros10B).isSome = true := by decide
example : sessionBootRawAt 20 twos7 = none := by decide
example : (sessionBootRawAt 27 twos7).isSome = true := by decide

/-- Same admission, different runtime fate (quantum 2, 16 ticks,
    budget 32; 19 instructions need 19 steps): left and balanced run
    to 0, right traps with `stackOverflow` — the 10th push. -/
example : ((sessionRunRaw 2 16 32 zeros10L).map (fun p => p.1.finished))
    = some [(1, [.int 0])] := by decide
example : ((sessionRunRaw 2 16 32 zeros10L).map (fun p => p.1.trapped))
    = some [] := by decide
example : ((sessionRunRaw 2 16 32 zeros10B).map (fun p => p.1.finished))
    = some [(1, [.int 0])] := by decide
example : ((sessionRunRaw 2 16 32 zeros10R).map (fun p => p.1.finished))
    = some [] := by decide
example : ((sessionRunRaw 2 16 32 zeros10R).map (fun p => p.1.trapped))
    = some [(1, Trap.stackOverflow)] := by decide

/-- The contrast, as one theorem: equal weight, equal fuel, equal
    bits — but the right-nested tree's budget stack slack (10)
    exceeds the session maxStack (9) and it traps, while the
    left-nested tree (slack 2) runs. Admission does not predict
    executability. -/
theorem weight_shape_disconnect :
    Raw.weight zeros10L = Raw.weight zeros10R ∧
    ((checkClosedWeighted 20 .int zeros10L).bind fun e => budget e)
      = some (19, 2) ∧
    ((checkClosedWeighted 20 .int zeros10R).bind fun e => budget e)
      = some (19, 10) ∧
    (sessionBootRawAt 20 zeros10L).isSome = true ∧
    (sessionBootRawAt 20 zeros10R).isSome = true ∧
    ((sessionRunRaw 2 16 32 zeros10L).map (fun p => p.1.finished))
      = some [(1, [.int 0])] ∧
    ((sessionRunRaw 2 16 32 zeros10R).map (fun p => p.1.trapped))
      = some [(1, Trap.stackOverflow)] := by
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

#print axioms weight_shape_disconnect
