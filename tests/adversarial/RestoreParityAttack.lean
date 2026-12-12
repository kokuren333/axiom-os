import AxiomProofs.GenSend
import AxiomProofs.RestoreCheck
import AxiomProofs.RestoreReason

/-! Lane 3 round 51 adversarial: restore reject-parity between the
    real entry and the GenSend gate, the capacity-2 completion record
    absent from the candidate type, and the seq132 refactor parity
    check (all executed with Lean 4.36.0; base commit 2f8126f).

    R51-1 (NEW, executed, design gap, no theorem broken): the real
    restore entry `restoreState` never applies the GenSend gate.
    `restoreState (cfg : BootConfig) (st : KernelState)` takes no
    `GenTable` and no pending-request list, and a repo-wide grep
    finds `checkRestoreGen` called from nowhere in `src/` (only
    `proofs/AxiomProofs/GenSend.lean`, `tests/`, and lane-3
    `GenCycleAttack.lean`). Executable witness below: with the
    key revoked, `checkRestoreGen` refuses the pending request
    (`false`), while the real entry admits the same state (`some`).
    Composition: after that admission, `commitSend` with the
    pre-revoke table still lands the value (R45-2's second half,
    re-pinned here as the restore-bypass composition). The gate
    that would have refused is never consulted by the entry; which
    table the host uses after restore is unconstrained by the
    entry. This extends R45-3 (caller obligation unproven and
    unwired): the obligation cannot be discharged by the entry as
    typed. Fix direction (lane 2 / Ren decision): carry the
    pending-request list and the generation table into the entry
    (a state-type / entry-signature change), or document that
    restore does not cover pending requests and the host must
    apply `checkRestoreGen` itself before committing any
    snapshot-supplied request (host obligation, currently
    unenforced and unwired).

    R51-2 (NEW, design gap, extends R50-3): the capacity-2
    discriminator (a completed-request-id record) does not exist
    in the candidate type at all. `KernelState`
    (`src/AxiomVM/Kernel.lean:230`) has exactly the fields
    `ready`, `finished`, `trapped`, `boxes`, `capacity`,
    `maxChannels`, `maxProcesses`, `maxCode`, `maxEnv`,
    `maxStackLimit`, `maxCaps`; a repo-wide grep for `completed`
    in `src/` finds only the word in prose comments. The only
    completion history is `finished`/`trapped` pids, not request
    ids. So the record R50-3 requires cannot be "added to the
    candidate" without a state-type change: two request histories
    (a resend vs two legitimate same-content requests) map to the
    same `KernelState`, and `restoreState` admits it either way.
    The executable model pin stays in `CapacityTwoDistinguish.lean`
    (R50-3); this item records the candidate-side fact. Lane 2
    design decision needed; lane 3 does not change the type.

    R51-3 (attack FAILS, executed): the seq132 refactor keeps
    reject-parity between the proof-side and implementation-side
    restore checks. `checkRestore` is `restoreCheckBase` by `rfl`
    and `checkRestoreBoot` is `restoreCheck` by `rfl`
    (already pinned in `tests/RestoreSurface.lean`); the two
    adversarial candidates A/B are refused by both
    `restoreCheck ⟨1, 1⟩` and `checkRestoreBoot 1 1`. The
    `≤` vs `=` difference between `checkRestoreAt` (host limits)
    and `checkRestoreBoot` (exact boot match) is intended
    strictness, not a break: a state with `capacity = 1` passes
    `checkRestoreAt 2 2` and fails `checkRestoreBoot 2 2`, as
    designed (documented in `RestoreCheck.lean`). No parity break
    found; attack scope and method recorded here.
    -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.GenSend
open AxiomVM.Kernel.RestorePolicy

/-- Shared state: two ready processes, no history, no boxes,
    capacity 1, maxChannels 2 (same shape as `cS` in
    `GenCycleAttack.lean`). -/
def pS : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

-- R51-1: grant (1, send 0) -> gen 0; the legitimate request is gen 0.
def pEmpty : GenTable := ⟨fun _ _ => none, fun _ _ => 0⟩
def pT0 : GenTable := applyOps pEmpty [.grant 1 (.send 0)]
def pLegit : SendReq := (mkReq pT0 1 0 (.nat 5)).getD ⟨0, 0, .nat 0, 0⟩
example : pLegit.gen = 0 := by decide

-- After revocation the GenSend restore gate refuses the pending request.
def pTRev : GenTable := applyOps pT0 [.revoke 1 (.send 0)]
example : checkRestoreGen 1 2 pS (policyOf pS) pTRev pS [pLegit] = false := by decide

-- The real entry admits the very same state (it never sees the table
-- or the pending list).
example : (restoreState ⟨1, 2⟩ pS).isSome = true := by decide

-- Composition: after that admission, the pre-revoke table still lands
-- the value -- the refused gate is bypassed, not merely unapplied.
example : (commitSend pT0 pS pLegit).map (·.boxes) = some [(0, [.nat 5])] := by decide

-- R51-3: reject-parity of the seq132 refactor holds on both
-- adversarial candidates, on both sides.
example : restoreCheck ⟨1, 1⟩ restoreCandidateA = false := by decide
example : checkRestoreBoot 1 1 restoreCandidateA = false := by decide
example : restoreCheck ⟨1, 1⟩ restoreCandidateB = false := by decide
example : checkRestoreBoot 1 1 restoreCandidateB = false := by decide

-- Intended strictness, not a break: `checkRestoreAt` uses `<=`
-- (host limits), `checkRestoreBoot` uses `=` (exact boot match).
example : checkRestoreAt 2 2 pS = true := by decide
example : checkRestoreBoot 2 2 pS = false := by decide
