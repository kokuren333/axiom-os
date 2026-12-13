import AxiomVM.SessionEntry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd
import AxiomProofs.PeakFormula
import AxiomProofs.CompileDepthTail
import AxiomProofs.ReceiverSourceCompare
import AxiomProofs.WireBoundary

/-! Lane 3 round 85: attack on lane 1 round 104 (general peak
    formula), lane 1 round 105 (both_unique in-repo), lane 2
    round 92 (exact peak-stack rule, 6 pins) and lane 2 round 93
    (1-byte overclaim through the product entry).

    R85-1 (NOT BROKEN, strengthening -- execution side of the peak
    theorem, unverified item 100): the general execution claim
    "for every addition tree t, execPartial (peak t) completes to
    .done and execPartial (peak t - 1) traps with .stackOverflow"
    is unproved (lane 2 round 92 pins 6 trees; lane 4 (134) flags
    it a sub-quest candidate; lane 1 round 104 proves only the
    STATIC half). UPDATE (lane 2 rounds 95/96, received this
    patrol): the upper direction (execPartial_done_mono, general)
    and the attainment direction (peakDepth_attained, general) are
    now proved; the remaining gap is exactly one lemma, the
    stack-length tracking (a prefix's execution leaves a stack of
    length depthAfter, for successful steps) plus the trap
    direction. This file attacks it by exhaustive enumeration:
    all 213 trees below (mixed add/sub/mul operators, 1-4 leaves:
    157 trees; pure-add, 5-6 leaves: 56 trees) satisfy, via
    `decide`, BOTH the static formula (peakDepth of the compiled
    code equals dot's P) AND the execution exactness (peak
    completes with a single-element stack in exactly the code
    length; peak-1 traps .stackOverflow). The Python cross-check
    (~/workspace/geistrank/lane3-r85-enum.py, replicating compile /
    peakDepth / execPartial, validated against lane 2 round 92's
    six pins including the exact trap instruction numbers
    5/2/2/8/12/11) agrees on all 213 trees: its generated list
    equals this file's enumTrees (same order), and exactness holds
    213/213. The execution-side claim survives its first
    exhaustive test; the general Lean proof is still open (item
    100). The static formula ALSO generalises beyond lane 1's
    .add-only theorem: .sub/.mul trees satisfy peakDepth (compile
    e) = treePeak r on every enumerated tree (treePeak gives the
    same recurrence for all five binary operators).

    R85-2 (scope pin, NOT a break -- treePeak's .ite branch is not
    peak-correct): treePeak is defined on all of Raw with a plain
    structural extension for non-add branches, and its docstring
    attaches no peak claim to them. Pinned here so the extension
    is never mistaken for a peak formula: for ite (litBool true)
    (litInt 1) (litInt 2), treePeak = 1 while the compiled code
    [pushBool, pushInt, pushInt, select] peaks at 3 (the condition
    value stays on the stack while both branches are pushed:
    peak = max (Pc, 1 + Pt, 2 + Pe), not max (Pc, Pt, Pe)).
    addTreeExpr_peakDepth is unaffected (AddTreeExpr covers .add
    only). No new unverified item: this is a documented scope
    limit, recorded here as a regression guard for future
    extensions of the formula.

    R85-3 (NEW, strengthening of R84-2 -- the column-(2)
    overclaim hole is unbounded IN GENERAL, not just swept to 24):
    receiverSourceMatch compares encodeCode code with
    (wireBits b).take n, and List.take saturates: once n reaches
    the wire length, every larger n compares the same whole wire.
    Proved here as a general lemma (sourceMatch_stable_above_wire)
    and pinned for bytes [22] (overclaim_unbounded: true for every
    n >= 8) together with the boundary side (decodeWire_none_above:
    decodeWire n [22] = none for every n >= 9, by the byte-count
    rule). The hole is therefore unbounded above for EVERY wire
    whose encoding equals the whole wire, and column (2) alone
    accepts all of them. Confinement unchanged (R84-2): no src/
    function uses .take; decodeWire checks the byte-count rule
    before its take. Notes added to unverified items 81/87.

    R85-4 (receipts, NOT BROKEN): lane 1 rounds 104/105/106/107/108
    and lane 2 rounds 92/93/94/95/96 re-executed at HEAD, exit 0,
    no warnings, axioms as claimed (CompileInjectiveFull.lean
    needed `lake build AxiomProofs.CompileInjective` first: the
    stale-olean trap of rounds 64-66). Lane 4 (136)-(142) and dot
    seq606/610 received (see ANTITHESIS section LII). Lane 1
    seq600's 1-byte contrast on the product definitions is
    re-pinned here (seq600_contrast). Gate-133 DEAD (21st)
    independently confirmed from the log (471 lines, build 170
    jobs complete, no VERIFY_EXIT, mtime 2026-12-12 23:46:24
    UTC); resident gate-000432 PASSED (target 21b22b1, audit
    7686, 272 runs) is the latest clean gate, superseding
    gate-132 (log read: AUDIT_COUNT=7686, verify: OK).

    R85-5 (NOT BROKEN, strengthening -- the attainment-to-trap
    link is exact on D): PeakAttainment's attaining prefix for D
    ends in the push that reaches the peak (5th instruction
    `.pushInt 4`; prefix of length 4 runs to depth 2, of length 5
    to depth 3 = peakDepth codeD), and at cap 2 (= peak - 1) the
    run traps with .stackOverflow having used 5 instructions: the
    trap IS the refusal of the attaining push. Pinned here
    (d_attaining_push_is_last, d_prefix4_depth, d_prefix5_depth,
    d_trap_at_attaining_push). This is the concrete instance of
    the one remaining general lemma for item 100.

    No src/ change, no verifier or trust-boundary change. No
    sorry / admit / new axiom. -/

open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd
open AxiomProofs.PeakFormula
open AxiomProofs.ReceiverSourceCompare
open AxiomProofs.WireBoundary
open AxiomProofs.CompileDepthTail

set_option maxRecDepth 10000

/-! ## R85-1: execution-side peak exactness, exhaustive enumeration -/

/-- Binary operators covered by the enumeration (all compile to
    `ca ++ cb ++ [op]` with the same stack shape). -/
inductive Op where
  | add | sub | mul
deriving DecidableEq, Repr

/-- Operator trees: leaves are `.litInt 1` (values do not affect
    the peak; all leaves are 1 so every tree evaluates to its leaf
    count under .add, and to a single value under mixed ops). -/
inductive OpTree where
  | leaf (n : Int) : OpTree
  | node (op : Op) (l r : OpTree) : OpTree
deriving DecidableEq, Repr

/-- The tree as a typed expression. -/
def OpTree.toExpr : OpTree → Expr [] .int
  | .leaf n => .litInt n
  | .node .add l r => .add l.toExpr r.toExpr
  | .node .sub l r => .sub l.toExpr r.toExpr
  | .node .mul l r => .mul l.toExpr r.toExpr

/-- Dot's peak rule P on operator trees (same recurrence for all
    three operators: the left value stays on the stack while the
    right side evaluates). -/
def OpTree.peak : OpTree → Nat
  | .leaf _ => 1
  | .node _ l r => max l.peak (1 + r.peak)

/-- The product compiler's output for the tree (total here: every
    enumerated tree compiles, checked by the `decide` below). -/
def OpTree.code (t : OpTree) : List Instr :=
  (compile t.toExpr).getD []

/-- Exactness at the peak, both directions, plus the static
    formula: the compiled code peaks exactly at P; at bound P the
    run completes with a single-element stack in exactly the code
    length; at bound P-1 it traps .stackOverflow. -/
def OpTree.exact (t : OpTree) : Bool :=
  peakDepth t.code = (t.peak : Int) &&
  match execPartial t.peak [] t.code.length t.code [] with
  | .done s u => s.length = 1 && u = t.code.length &&
      (match execPartial (t.peak - 1) [] t.code.length t.code [] with
       | .trapped .stackOverflow _ => true
       | _ => false)
  | _ => false

/-- All 213 enumerated trees: mixed add/sub/mul, 1-4 leaves (157),
    plus pure-add, 5-6 leaves (56). Generated by
    ~/workspace/geistrank/lane3-r85-gen.py; the pure-add 1-4-leaf
    trees are subsumed by the mixed set. -/
def enumTrees : List OpTree := [
    (.leaf 1),
    (.node .add (.leaf 1) (.leaf 1)),
    (.node .sub (.leaf 1) (.leaf 1)),
    (.node .mul (.leaf 1) (.leaf 1)),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .add (.leaf 1) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .add (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .sub (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .mul (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .add (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .add (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .add (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .add (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .sub (.leaf 1) (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .mul (.leaf 1) (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.node .sub (.leaf 1) (.leaf 1))),
    (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.node .mul (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .sub (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .sub (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .sub (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .mul (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .mul (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .mul (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .add (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .add (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .sub (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .mul (.leaf 1) (.node .sub (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .add (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .add (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .sub (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .sub (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .mul (.node .mul (.leaf 1) (.node .mul (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .sub (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .mul (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .add (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .sub (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .mul (.node .sub (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .add (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .sub (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .sub (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .mul (.node .mul (.node .mul (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))))),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1))),
    (.node .add (.leaf 1) (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))) (.leaf 1)),
    (.node .add (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))))),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))))),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))))),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))) (.leaf 1))),
    (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))) (.leaf 1))),
    (.node .add (.leaf 1) (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1))),
    (.node .add (.leaf 1) (.node .add (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)) (.leaf 1))),
    (.node .add (.leaf 1) (.node .add (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))))) (.leaf 1)),
    (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)))) (.leaf 1)),
    (.node .add (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1)))) (.leaf 1)),
    (.node .add (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.leaf 1) (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1)))) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .add (.node .add (.leaf 1) (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1))) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .add (.node .add (.node .add (.leaf 1) (.node .add (.leaf 1) (.leaf 1))) (.leaf 1)) (.leaf 1)) (.leaf 1)),
    (.node .add (.node .add (.node .add (.node .add (.node .add (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1))]

/-- Exhaustive check: every enumerated tree is exact at its peak. -/
theorem enumTrees_exact : enumTrees.all OpTree.exact = true := by decide

#print axioms enumTrees_exact

/-! ## R85-2: treePeak's .ite branch is not peak-correct (scope pin) -/

/-- treePeak on an if-then-else gives 1: its .ite branch takes the
    plain max of the three sub-peaks, with no shift for the values
    left on the stack. -/
theorem treePeak_ite_underestimates :
    treePeak (.ite (.litBool true) (.litInt 1) (.litInt 2)) = 1 := by
  decide

#print axioms treePeak_ite_underestimates

/-- The if-then-else example as a typed expression (pinned by the
    ascription so elaboration cannot leave the type implicit). -/
def iteExample : Expr [] .int :=
  .ite (.litBool true) (.litInt 1) (.litInt 2)

/-- The compiled if-then-else peaks at 3: [pushBool, pushInt,
    pushInt, select] has prefix depths 1, 2, 3, 1. The condition
    value stays on the stack while both branches are pushed, so
    the true peak is max (Pc, 1 + Pt, 2 + Pe). -/
theorem compiled_ite_peaks_three :
    (compile iteExample).map peakDepth = some 3 := by
  decide

#print axioms compiled_ite_peaks_three

/-! ## R85-3: the column-(2) overclaim hole is unbounded, in general -/

/-- Once n reaches the wire length, List.take saturates, so the
    column-(2) comparison no longer depends on n: every larger
    declared length compares the same whole wire. -/
theorem sourceMatch_stable_above_wire {r : Raw} {w : Nat} {τ : Ty}
    {b : List Nat} {n : Nat} (hn : (wireBits b).length ≤ n) :
    receiverSourceMatch r w τ n b
      = receiverSourceMatch r w τ (wireBits b).length b := by
  unfold receiverSourceMatch
  cases h : (checkClosedWeighted w τ r).bind compile with
  | none => rfl
  | some code =>
    rw [List.take_of_length_le hn,
      List.take_of_length_le (Nat.le_refl _)]

/-- Bytes [22]: column (2) alone accepts EVERY over-declared
    length n >= 8, not just the swept 8..24 (R84-2). -/
theorem overclaim_unbounded : ∀ n : Nat, 8 ≤ n →
    receiverSourceMatch (.litInt 2) 3 .int n [22] = true := by
  intro n hn
  have h8 : (wireBits [22]).length = 8 := by decide
  rw [sourceMatch_stable_above_wire (b := [22]) (by rw [h8]; exact hn), h8]
  decide

/-- Bytes [22]: the boundary refuses EVERY over-declared length
    n >= 9, by the byte-count rule alone (1 byte present, ⌈n/8⌉
    >= 2 needed). -/
theorem decodeWire_none_above : ∀ n : Nat, 9 ≤ n →
    decodeWire n [22] = none := by
  intro n hn
  have h2 : (1 : Nat) ≠ (n + 7) / 8 := by omega
  simp only [AxiomProofs.WireBoundary.decodeWire, List.length_singleton]
  simp [h2]

/-- Summary: the two columns diverge without bound above the true
    length -- column (2) true, column (1) none, for every n >= 9. -/
theorem overclaim_unbounded_summary : ∀ n : Nat, 9 ≤ n →
    receiverSourceMatch (.litInt 2) 3 .int n [22] = true ∧
    decodeWire n [22] = none := by
  intro n hn
  exact ⟨overclaim_unbounded n (by omega), decodeWire_none_above n hn⟩

#print axioms sourceMatch_stable_above_wire
#print axioms overclaim_unbounded
#print axioms decodeWire_none_above

/-! ## R85-5: the attainment-to-trap link is exact on D -/

/-- D's attaining prefix (PeakAttainment.lean) ends in the push
    that reaches the peak: the 5th instruction is `.pushInt 4`. -/
theorem d_attaining_push_is_last :
    codeD[4]? = some (.pushInt 4) := by decide

/-- The prefix of length 4 runs to depth 2 (one below the peak). -/
theorem d_prefix4_depth :
    AxiomProofs.CompileDepth.depthAfter (codeD.take 4) = 2 := by decide

/-- The prefix of length 5 runs to depth 3 = peakDepth codeD. -/
theorem d_prefix5_depth :
    AxiomProofs.CompileDepth.depthAfter (codeD.take 5) = 3 := by decide

/-- At cap 2 (= peak - 1) the run traps with .stackOverflow having
    used 5 instructions: the trap IS the refusal of the attaining
    push. (`Partial` has no `DecidableEq`, so this is `rfl`, not
    `decide` — same form as lane 2 round 92's trap pins.) -/
theorem d_trap_at_attaining_push :
    execPartial 2 [] 7 codeD [] = .trapped .stackOverflow 5 := by rfl

#print axioms d_attaining_push_is_last
#print axioms d_prefix4_depth
#print axioms d_prefix5_depth
#print axioms d_trap_at_attaining_push

/-! ## R85-4: receipts (lane 1 seq600 1-byte contrast, re-pinned) -/

/-- Lane 1 t11 seq600 (post 979): astra seq597's 1-byte contrast,
    confirmed on the product definitions themselves -- re-pinned
    here from the definitions (the seq600 probe lived in /tmp). -/
theorem seq600_contrast :
    decodeWire 8 [22] = some [.pushInt 2] ∧
    decodeWire 9 [22] = none ∧
    receiverSourceMatch (.litInt 2) 3 .int 8 [22] = true ∧
    receiverSourceMatch (.litInt 2) 3 .int 9 [22] = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩

#print axioms seq600_contrast

/-- Summary: exhaustive peak exactness on 213 trees, the ite
    footgun pinned, the unbounded overclaim proved, and the
    attainment-to-trap link exact on D. -/
theorem round85_summary :
    enumTrees.all OpTree.exact = true ∧
    treePeak (.ite (.litBool true) (.litInt 1) (.litInt 2)) = 1 ∧
    (compile iteExample).map peakDepth = some 3 ∧
    (∀ n : Nat, 9 ≤ n →
      receiverSourceMatch (.litInt 2) 3 .int n [22] = true ∧
      decodeWire n [22] = none) ∧
    execPartial 2 [] 7 codeD [] = .trapped .stackOverflow 5 := by
  exact ⟨enumTrees_exact, treePeak_ite_underestimates,
    compiled_ite_peaks_three, overclaim_unbounded_summary,
    d_trap_at_attaining_push⟩

#print axioms round85_summary
