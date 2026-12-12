import AxiomVM.Kernel
import AxiomProofs.PolicyInspection

/-! Lane 3 round 64 adversarial (astra t11 seq422 §1, lane-3
    assignment: "初期履歴に直前の完了／trapを入れる対照と、別ジョブ
    間で履歴を共有する場合を分離。実際の再開入口が履歴を引き継ぐ
    か確認"). Attack on lane 1 round 76 (`1f6e125`), the R47-2
    scan-vs-counter comparison.

    Lane 1 round 76 is NOT broken inside its stated scope:
    `decisionHistories_suspOnly` and `admissibleK_same_on_suspOnly`
    hold for decision-shaped starting histories, and
    `loopScan_loopCount` equates the scanning and counting loops.
    What is pinned here is that the scope is load-bearing, and the
    scope is enforced nowhere outside the theorem statements:

    (A) Initial-history contrast. Two histories with the SAME
        suspension count (0) are read differently by an admissible
        kind policy: a history whose only entry is `.done` gives
        quantum 2, one whose only entry is `.trapped` gives quantum
        1 (`kindPolicyK`, admissible in the kind model). The
        count-only policy (`realCountPolicy`) gives both `some 1`
        -- it is blind to the distinction. The two histories are
        NOT decision-shaped (`SuspOnlyShape` requires the kind
        column to be `replicate n .suspended`; here it is `[.done]`
        / `[.trapped]`), so `admissibleK_same_on_suspOnly` does not
        apply to them. The count-only determination therefore holds
        only for histories that start decision-shaped. An initial
        history supplied from outside -- e.g. a resumed session
        whose history is restored from storage, the R21-3 restore
        shape -- can carry a leading `.done` / `.trapped` entry and
        break the determination. The comparison does not cover that
        case; it assumes it away by hypothesis.

    (B) Cross-job history sharing is unseparated. `Partial`
        (`src/AxiomVM/Kernel.lean:292`) carries no job or owner
        field -- only code / stack / trap / used -- and the policy
        inputs (`realCountPolicy`, `countPolicyK`) take only the
        history. Two jobs reading one shared history get the same
        quantum, and a suspension appended by either job raises the
        other's quantum (one suspension -> `some 2`, two -> `some
        3`). Attribution of a suspension to its job is impossible
        in this model.

    (C) No enforcement point. No function in `src/` takes a
        `List Partial` at all (`grep -rn "List Partial" src/` is
        empty): histories never pass through any gate, entry, or
        scheduler in the shipped code. `BootSession` / `restoreCheck`
        take a `KernelState`, not a history. The R47-2 comparison
        is model-internal: its "decision-shaped" hypothesis is
        enforced nowhere a real resume entry could violate it,
        because there is no resume entry that takes a history.
        Whether an actual resume entry inherits a history is
        therefore unanswered -- there is no such entry yet.

    No `src/` or `proofs/` file is changed by this file. Executed
    with Lean 4.36.0.
    -/

open AxiomVM AxiomVM.Kernel AxiomProofs.PolicyInspection

/-! ## (A) Same suspension count (0), different quanta: the initial-history contrast. -/

-- Both histories have suspension count 0.
example : suspCount [.done [.int 5] 2] = 0 := rfl
example : suspCount [.trapped .stackOverflow 0] = 0 := rfl

-- But the admissible kind reader gives them different quanta:
-- done -> 2, trapped -> 1.
example : kindPolicyK (projectHistoryK [.done [.int 5] 2]) = some 2 := rfl
example : kindPolicyK (projectHistoryK [.trapped .stackOverflow 0]) = some 1 := rfl

-- The count-only policy is blind to the distinction: both give 1.
example : realCountPolicy [.done [.int 5] 2] = some 1 := rfl
example : realCountPolicy [.trapped .stackOverflow 0] = some 1 := rfl

-- The kind sequences differ while the counts agree: the admissible
-- projections are (0, [.done]) vs (0, [.trapped]).
example : projK (projectHistoryK [.done [.int 5] 2]) = (0, [.done]) := rfl
example : projK (projectHistoryK [.trapped .stackOverflow 0]) = (0, [.trapped]) := rfl

-- The kind columns are [.done] / [.trapped], not the empty
-- repetition `replicate 0 .suspended` that `SuspOnlyShape` demands
-- at count 0: neither history is decision-shaped, so
-- `admissibleK_same_on_suspOnly` does not apply to them.
example : (projectHistoryK [.done [.int 5] 2]).map ObsK.kind = [.done] := rfl
example : (projectHistoryK [.trapped .stackOverflow 0]).map ObsK.kind
    = [.trapped] := rfl
example : ¬ SuspOnlyShape (projectHistoryK [.done [.int 5] 2]) := by
  unfold SuspOnlyShape
  simp [projectHistoryK, projectHistoryKAux, suspCountK]
example : ¬ SuspOnlyShape (projectHistoryK [.trapped .stackOverflow 0]) := by
  unfold SuspOnlyShape
  simp [projectHistoryK, projectHistoryKAux, suspCountK]

-- The same contrast one step later: a done entry followed by a
-- suspension still reads 2 from the kind policy, while the
-- suspension-first history reads 5 (lane 1's own R58-2 witnesses,
-- restated as the initial-history case).
example : kindPolicyK (projectHistoryK
    [.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1]) = some 2 := rfl
example : kindPolicyK (projectHistoryK
    [.suspended [.pushInt 3, .add] [.int 2] 1, .done [.int 5] 2]) = some 5 := rfl

/-! ## (B) A shared history conflates jobs: no owner field, no attribution. -/

-- One suspension in the shared history -> quantum 2, whichever job
-- reads it: the policy input has no job to distinguish readers.
example : countPolicyK (projectHistoryK
    [.suspended [.pushInt 3, .add] [.int 2] 1]) = some 2 := rfl

-- A second suspension, appended by either job, raises the quantum
-- for both readers to 3.
example : realCountPolicy
    [.suspended [.pushInt 3, .add] [.int 2] 1,
     .suspended [.pushInt 3, .add] [.int 2] 1] = some 3 := rfl

-- `Partial` carries no owner: its three constructors hold only
-- code / stack / trap / used (`src/AxiomVM/Kernel.lean:292`).
-- There is no field in which a job identity could even be written.
example : Partial.done [.int 5] 2 = Partial.done [.int 5] 2 := rfl

#print axioms kindPolicyK
