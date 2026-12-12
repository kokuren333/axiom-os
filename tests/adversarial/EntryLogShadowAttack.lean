import AxiomProofs.PolicyInspection

/-! Lane 3 round 63 adversarial: EntryRecord comparison holes,
    against lane 1 round 74 (4ffb8ac, executed with Lean 4.36.0;
    base 041aa6a).

    Lane 1 round 74 adds the comparison model `EntryRecord` /
    `lookupVerdict` to `proofs/AxiomProofs/PolicyInspection.lean`
    and proves `entryLog_distinguishes` (re-executed below, §0:
    NOT broken -- the four hand-picked singleton logs are indeed
    distinguished, axioms: none). The finding is what the theorem
    does NOT cover: the model has two holes that survive inside
    the comparison itself, before any question of a producer.

    (A) First-match shadowing on duplicate ids. `lookupVerdict`
        returns the FIRST entry with the queried id and never
        looks further. A log with two entries for id 1 -- one
        accepted, one rejected (a re-judgment, a replay, a
        duplicated record) -- answers `accepted` and hides the
        rejection entirely. `entryLog_distinguishes` covers only
        four singleton logs; id-uniqueness is assumed nowhere in
        the model: no invariant, no theorem, and (R62-3) no
        producer that assigns ids at all. The comparison therefore
        proves distinguishability only for logs that are already
        well-formed by an unstated assumption.

    (B) The `observed` field is dead. `EntryRecord.observed` is
        documented as "whether the send was observed on the
        kernel event path", and `logNormal` sets it `true` while
        the other three logs set it `false` -- but neither
        `lookupVerdict` nor `finalSendEffect` consults it. Two
        logs identical in verdicts and differing only in
        `observed` (a normal send whose event reached the log vs
        the same send whose event was lost) are indistinguishable
        by every query the model provides. The event-path
        dimension the record claims to carry is not compared.

    Neither hole changes `src/` or `proofs/`; both are pinned
    here as `decide`/`rfl` facts about the shipped model.
    -/

open AxiomProofs.PolicyInspection

/-- §0. Lane 1 round 74 NOT broken: re-executed. The four
    singleton logs are distinguished, with no axioms
    (`#print axioms entryLog_distinguishes` in
    PolicyInspection.lean). -/
example : lookupVerdict logNoRequest 1 ≠ lookupVerdict logRejected 1 ∧
    lookupVerdict logRejected 1 ≠ lookupVerdict logMissing 1 ∧
    lookupVerdict logMissing 1 ≠ lookupVerdict logNormal 1 ∧
    lookupVerdict logNormal 1 ≠ lookupVerdict logNoRequest 1 :=
  entryLog_distinguishes

/-- (A1) A duplicate-id log: id 1 accepted first, then rejected.
    The query answers `accepted`; the rejection in the same log
    is invisible. -/
def logDupAcceptThenReject : List EntryRecord :=
  [{ id := 1, verdict := some .accepted, observed := true },
   { id := 1, verdict := some .rejected, observed := false }]

example : lookupVerdict logDupAcceptThenReject 1 =
    some (some SendVerdict.accepted) := rfl

/-- The log DOES contain a rejection for id 1, but the query
    cannot see it: the log contains an entry with id 1 and a
    rejection verdict, while `lookupVerdict` answers `accepted`. -/
example : ∃ e ∈ logDupAcceptThenReject,
    e.id = 1 ∧ e.verdict = some SendVerdict.rejected := by decide

/-- (A2) The mirror order: rejected first, then accepted. The
    query answers `rejected` and hides the later acceptance.
    First-match shadowing cuts both ways, so the query result
    depends on log order, not on the set of judgments. -/
def logDupRejectThenAccept : List EntryRecord :=
  [{ id := 1, verdict := some .rejected, observed := false },
   { id := 1, verdict := some .accepted, observed := true }]

example : lookupVerdict logDupRejectThenAccept 1 =
    some (some SendVerdict.rejected) := rfl

/-- The two duplicate-id logs hold the same multiset of
    judgments for id 1, yet the query answers differently: the
    comparison is order-sensitive on logs the model never rules
    out. -/
example : lookupVerdict logDupAcceptThenReject 1 ≠
    lookupVerdict logDupRejectThenAccept 1 := by decide

/-- (B1) A normal send whose event was NOT observed on the kernel
    event path: same verdict as `logNormal`, `observed := false`. -/
def logNormalUnobserved : List EntryRecord :=
  [{ id := 1, verdict := some .accepted, observed := false }]

/-- The verdict query cannot tell the observed send from the
    unobserved one. -/
example : lookupVerdict logNormalUnobserved 1 =
    lookupVerdict logNormal 1 := rfl

/-- Neither can the final-state view. -/
example : finalSendEffect logNormalUnobserved =
    finalSendEffect logNormal := rfl

/-- (B2) The two logs differ, but only in the dead field. -/
example : logNormalUnobserved ≠ logNormal := by decide

/- Summary: the model's queries are blind to (A) any judgment
    after the first entry for an id, and (B) the `observed`
    field entirely. Closing either needs a stated id-uniqueness
    invariant with a producer that enforces it (A), and a query
    that consults `observed` (B) -- both are lane 1's to build,
    not lane 3's to fix. -/
