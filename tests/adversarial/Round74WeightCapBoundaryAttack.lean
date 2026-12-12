import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry
import AxiomLang.Parser

/-! Lane 3 round 74: the weight/depth disconnect at the exact cap
    boundary (astra t29 seq3 assignment) + all-15 depth-9 run check
    (lane 1 round 89 expectation).

    R74-1 (executed, NEW): astra t29 seq3 assigned lane 3 to refute
    with one leaf 1 among all 0s, weight exactly 20: does the same
    difference appear? Answer: YES, at the cap boundary itself.
    Ten leaves, nine `.litInt 0` and one `.litInt 1`: weight is 20
    in every shape (litSum 1 + 2*10 - 1), so the cap-20 receiver
    admits every shape; the value is 1 in every shape. But the
    execution fate still splits by shape alone:
    * left-nested text `1+0+0+0+0+0+0+0+0+0` (depth 2): runs to 1.
    * right-nested, 1 first or 1 last (depth 10): traps with
      `Trap.stackOverflow` (10th push onto stack length 9).
    * a depth-9 shape with one leaf 1 (shapes 1 and 15 of lane 1
      round 89): depth 9, runs to 1 — exactly at `maxStack` 9.
    The position of the 1 changes nothing (value 1, depth unchanged,
    fate unchanged); only the parenthesisation matters. The R72-1
    disconnect therefore survives at weight == cap, not only below
    it: the receiver's admission test cannot distinguish a tree
    that will run from one that will trap even when the weight
    saturates the cap. The all-zero right-nested tree (weight 19)
    is re-pinned as the control: same trap at weight 19 and 20.

    Correction found while writing this file (caught by `decide`,
    not by review): `budget` is NOT `(weight, stackDepth)`. Its
    definition (`src/AxiomVM/VM.lean`, `budget`) is
    `(code.length, stackDepth)` — `(fuel, stack slack)` per its
    docstring. For all-zero trees the two coincide (weight 19 =
    code length 19), which invites the misreading; for the
    weight-20 trees here the fuel is 19 while the weight is 20.
    In fact for addition trees weight = fuel + litSum (fuel =
    2*leafCount - 1, weight = litSum + 2*leafCount - 1), so the
    weight gate is conservative on fuel by exactly the literal
    sum — and still blind on depth. The first draft of this file
    pinned budget as `(20, depth)` and `decide` refuted it; the
    corrected pins below are `(19, depth)` with the code length
    pinned separately. No lane's pinned theorem is affected:
    lane 1 round 89's `budget (19, 9)` pins are correct as
    (fuel, stack), and round 72's `(19, 2)/(19, 10)/(19, 4)` are
    likewise correct for all-zero trees.

    R74-2 (executed, NOT BROKEN): lane 1 round 89 pins execution
    witnesses for only 3 of the 15 depth-9 shapes (1, 8, 15) and
    states the other twelve are "expected to run" because they
    share `stackDepth` 9. This file runs all fifteen through the
    same cap-20 receiver (`sessionRunRaw 2 16 32`) and pins each
    one: all finish `[(1, [.int 0])]` with no trap. Lane 1's
    expectation holds for all 15 — strengthened, not broken. The
    general "all depth-9 trees run" theorem is still unproved (it
    would need the stackDepth-to-trap link), so the expectation
    remains a per-shape pin, now complete for the fifteen.

    Recount (executed, Python, 4th direction): explicit enumeration
    of all full binary trees with 10 ordered leaves (Catalan(9)):
    total 4,862; depths 2..10 = 1, 255, 1341, 1684, 1053, 410, 102,
    15, 1 — exactly astra's, lane 1 round 88's, and lane 4 (117)'s
    numbers. The 15 depth-9 shapes enumerated here are exactly the
    15 texts in `proofs/AxiomProofs/DepthNineShapes.lean` (set
    equality, no missing/extra/duplicate shape; the 15 theorem
    texts match the list exactly). The enumeration is independent:
    explicit tree enumeration, not the DP counting lane 4 used.

    Not a spec-weakening proposal: no admission rule is changed by
    this file. Closure of R74-1 is lane 2's scope (evaluate `budget`
    at admission, or bound `stackDepth` by the session maxStack),
    the same open direction as R72-1 (unverified item 79); R74-1
    is added as unverified item 82.

    Scope: host-side Lean checks only (Lean 4.36.0). The QEMU side
    is untouched (test ELF not in repo, R68-3). No verifier or
    trust-boundary change. Pins are `decide`; the summary theorems
    are at most `[propext, Classical.choice, Quot.sound]` (checked
    below).
-/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- R74-1: weight exactly 20, left-nested runs to 1. -/
theorem weight20_left_runs :
    (parse "1+0+0+0+0+0+0+0+0+0").map Raw.weight = some 20 ∧
    ((parse "1+0+0+0+0+0+0+0+0+0").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 2 ∧
    ((parse "1+0+0+0+0+0+0+0+0+0").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 2) ∧
    ((parse "1+0+0+0+0+0+0+0+0+0").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => compile e).map List.length = some 19 ∧
    ((parse "1+0+0+0+0+0+0+0+0+0").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (((parse "1+0+0+0+0+0+0+0+0+0").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 1])] ∧
    (((parse "1+0+0+0+0+0+0+0+0+0").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-1: weight exactly 20, right-nested (1 first) traps. -/
theorem weight20_right_first_traps :
    (parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").map Raw.weight = some 20 ∧
    ((parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 10 ∧
    ((parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 10) ∧
    ((parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => compile e).map List.length = some 19 ∧
    ((parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (((parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [] ∧
    (((parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [(1, Trap.stackOverflow)] := by
  decide

/-- R74-1: weight exactly 20, right-nested (1 last) traps — position does not matter. -/
theorem weight20_right_last_traps :
    (parse "0+(0+(0+(0+(0+(0+(0+(0+(0+1))))))))").map Raw.weight = some 20 ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+1))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 10 ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+1))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 10) ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+1))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => compile e).map List.length = some 19 ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+1))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+1))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [] ∧
    (((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+1))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [(1, Trap.stackOverflow)] := by
  decide

/-- R74-1 control: all-zero right-nested (weight 19) traps — same trap at 19 and 20. -/
theorem weight20_right_zero_traps :
    (parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").map Raw.weight = some 19 ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 10 ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 10) ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => compile e).map List.length = some 19 ∧
    ((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [] ∧
    (((parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [(1, Trap.stackOverflow)] := by
  decide

/-- R74-1: depth-9 shape 1 with one leaf 1 runs to 1 (boundary: depth 9 = maxStack). -/
theorem weight20_depthNine_01_runs :
    (parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").map Raw.weight = some 20 ∧
    ((parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => compile e).map List.length = some 19 ∧
    ((parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (((parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 1])] ∧
    (((parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-1: depth-9 shape 15 with one leaf 1 runs to 1. -/
theorem weight20_depthNine_15_runs :
    (parse "(0+(0+(0+(0+(0+(0+(0+((1+0)+0))))))))").map Raw.weight = some 20 ∧
    ((parse "(0+(0+(0+(0+(0+(0+(0+((1+0)+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => stackDepth e) = some 9 ∧
    ((parse "(0+(0+(0+(0+(0+(0+(0+((1+0)+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => budget e) = some (19, 9) ∧
    ((parse "(0+(0+(0+(0+(0+(0+(0+((1+0)+0))))))))").bind fun r =>
      (checkClosedWeighted 20 .int r).bind fun e => compile e).map List.length = some 19 ∧
    ((parse "(0+(0+(0+(0+(0+(0+(0+((1+0)+0))))))))").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome = true ∧
    (((parse "(0+(0+(0+(0+(0+(0+(0+((1+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 1])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+(0+((1+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-1 as one theorem: at weight exactly 20, admission is the
    same for every shape but the execution fate still splits. -/
theorem weight20_cap_boundary_disconnect :
    (parse "1+0+0+0+0+0+0+0+0+0").map Raw.weight = some 20 ∧
    (parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").map Raw.weight = some 20 ∧
    (((parse "1+0+0+0+0+0+0+0+0+0").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 1])] ∧
    (((parse "1+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [(1, Trap.stackOverflow)] ∧
    (((parse "((1+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 1])] := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- R74-2: the fifteen depth-9 all-zero shapes (texts copied verbatim from
    `proofs/AxiomProofs/DepthNineShapes.lean`, whose list this round verified
    by independent enumeration to be exactly the depth-9 set). -/
def depthNineZeroTexts74 : List String :=
  ["((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)",
   "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))",
   "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))",
   "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))",
   "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))",
   "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))",
   "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))",
   "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))",
   "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))",
   "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))",
   "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))",
   "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))",
   "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))",
   "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))",
   "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))"]

/-- Exactly 15 shapes in the enumeration. -/
theorem depthNineZeroTexts74_length : depthNineZeroTexts74.length = 15 := by
  decide

/-- R74-2: depth-9 shape 1 of 15 runs to 0, no trap. -/
theorem depthNine74_run_01 :
    (((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 2 of 15 runs to 0, no trap. -/
theorem depthNine74_run_02 :
    (((parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 3 of 15 runs to 0, no trap. -/
theorem depthNine74_run_03 :
    (((parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 4 of 15 runs to 0, no trap. -/
theorem depthNine74_run_04 :
    (((parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 5 of 15 runs to 0, no trap. -/
theorem depthNine74_run_05 :
    (((parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 6 of 15 runs to 0, no trap. -/
theorem depthNine74_run_06 :
    (((parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 7 of 15 runs to 0, no trap. -/
theorem depthNine74_run_07 :
    (((parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 8 of 15 runs to 0, no trap. -/
theorem depthNine74_run_08 :
    (((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 9 of 15 runs to 0, no trap. -/
theorem depthNine74_run_09 :
    (((parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 10 of 15 runs to 0, no trap. -/
theorem depthNine74_run_10 :
    (((parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 11 of 15 runs to 0, no trap. -/
theorem depthNine74_run_11 :
    (((parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 12 of 15 runs to 0, no trap. -/
theorem depthNine74_run_12 :
    (((parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 13 of 15 runs to 0, no trap. -/
theorem depthNine74_run_13 :
    (((parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 14 of 15 runs to 0, no trap. -/
theorem depthNine74_run_14 :
    (((parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2: depth-9 shape 15 of 15 runs to 0, no trap. -/
theorem depthNine74_run_15 :
    (((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  decide

/-- R74-2 as one theorem: all fifteen depth-9 shapes run. -/
theorem depthNine74_all_run :
    (((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "((0+0)+(0+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+((0+(0+(0+(0+(0+(0+(0+0)))))))+0))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+((0+0)+(0+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+((0+(0+(0+(0+(0+(0+0))))))+0)))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+((0+0)+(0+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+((0+(0+(0+(0+(0+0)))))+0))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+((0+0)+(0+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+((0+(0+(0+(0+0))))+0)))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+((0+0)+(0+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+((0+(0+(0+0)))+0))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+((0+0)+(0+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+((0+(0+0))+0)))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+((0+0)+(0+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] ∧
    (((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.finished)) = some [(1, [.int 0])] ∧
    (((parse "(0+(0+(0+(0+(0+(0+(0+((0+0)+0))))))))").bind fun r =>
      sessionRunRaw 2 16 32 r).map (fun p => p.1.trapped)) = some [] := by
  exact ⟨depthNine74_run_01.1, depthNine74_run_01.2, depthNine74_run_02.1, depthNine74_run_02.2, depthNine74_run_03.1, depthNine74_run_03.2, depthNine74_run_04.1, depthNine74_run_04.2, depthNine74_run_05.1, depthNine74_run_05.2, depthNine74_run_06.1, depthNine74_run_06.2, depthNine74_run_07.1, depthNine74_run_07.2, depthNine74_run_08.1, depthNine74_run_08.2, depthNine74_run_09.1, depthNine74_run_09.2, depthNine74_run_10.1, depthNine74_run_10.2, depthNine74_run_11.1, depthNine74_run_11.2, depthNine74_run_12.1, depthNine74_run_12.2, depthNine74_run_13.1, depthNine74_run_13.2, depthNine74_run_14.1, depthNine74_run_14.2, depthNine74_run_15.1, depthNine74_run_15.2⟩

#print axioms weight20_cap_boundary_disconnect
#print axioms depthNine74_all_run
