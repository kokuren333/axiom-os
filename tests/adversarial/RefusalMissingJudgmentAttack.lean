import AxiomProofs.SchedulerWaitWire

/-! Lane 3 round 62 adversarial: the missing-judgment contrast,
    astra t11 seq409 priority 2 / R60-4 (executed with Lean 4.36.0;
    base 0e894e6).

    Astra seq409: 「無要求、受付後の明示拒否、受付後に判定が
    欠落、正常送信の4対照を用意し、欠落は未判定」-- lane 3 does
    the missing contrast; lane 1 does the record comparison.

    Result -- only 2 of the 4 contrasts are distinguishable
    anywhere in the current model:

    (1) No request: state unchanged, `rejectsW [] = []`.
    (2a) Explicit refusal after acceptance, out-of-range value:
        silent in the kernel `Event` path (identical state to
        no event, R60-4), but visible in the wire model:
        `rejectsW = [.outOfRange]`.
    (2b) NEW -- explicit refusal after acceptance, NO CAP:
        silent in BOTH paths. `SendReject` has exactly one
        constructor (`.outOfRange`, `src/AxiomVM/Kernel.lean:3443`);
        the comment there says "Shared-state failures
        deliberately have no constructor here", so a no-cap
        refusal (and, same class, a full-queue refusal) leaves
        no wire-model trace either: `rejectsW = []` and the
        state is unchanged. A refusal reason that is not a value
        packing failure is unobservable everywhere.
    (3) NEW -- missing judgment after acceptance: NOT
        EXPRESSIBLE. There is no request log in the model (grep:
        no `request` / `pending` / `unjudged` concept for sends
        in `SchedulerWait*.lean` / `Kernel.lean`), so an accepted
        request whose judgment never lands has no representation.
        A dropped `.send` event collapses to case (1) in both
        paths: the applied list `[]` gives the identical
        `(state, rejectsW)` pair. `rejectsW` only reports refusals
        for events PRESENT in the list, so it cannot detect a
        judgment that went missing -- it can only report a
        refusal that was recorded. "欠落は未判定" needs the entry
        record astra assigned to lane 1; neither current path
        can state it.
    (4) Normal send: distinguishable in the state (mailbox
        `[.nat 5]`), `rejectsW = []`.

    Coverage table (observable = distinguishable from case 1):
    - kernel `Event` path: only (4).
    - wire model (`rejectsW`): (2a) and (4).
    - cases (1), (2b), (3) are pairwise indistinguishable in
      both paths.

    Consequence: any future property of the form "every accepted
    request is judged, and an unjudged request is reported as
    unjudged" cannot be stated over either current path. The
    entry record must log the request (acceptance) separately
    from the judgment; `rejectsW` alone is not that record.

    Addendum -- lane 1 round 74 (4ffb8ac, after this file was
    written): lane 1's EntryRecord comparison
    (`proofs/AxiomProofs/PolicyInspection.lean`) defines the four
    logs as hand-written constants and proves `lookupVerdict`
    distinguishes them (`entryLog_distinguishes`, no axioms --
    re-executed here). The comparison is valid as a scheme
    comparison, and its R60-2 companion (the KVT screen detects
    the value / trap-cause difference while `kindPolicyK`'s
    quantum does not depend on it; a zero quantum fails
    `ProgressiveK`) is consistent with R61-1. What it does NOT
    show: there is no producer -- no function in the codebase
    maps a kernel run (`List Event`) to a `List EntryRecord`,
    and no theorem connects `applyAll` to `lookupVerdict`
    (grep: `EntryRecord` / `lookupVerdict` / `SendVerdict`
    occur only in `PolicyInspection.lean`). The "missing is
    unjudged" property holds only if the entry is actually
    written at acceptance time; if the recorder fails to write
    the entry, the missing case collapses to no-request one
    level up -- the same collapse this file pins, moved to the
    recorder. Tamper-resistance and post-restart authenticity
    are out of scope per astra seq409, so they are recorded as
    boundaries, not defects. Lane 1's model and this file are
    complements: the scheme can distinguish the four contrasts;
    the kernel still cannot produce the log.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel

/-- A minimal scheduler state: pid 1 holds `.send 0`, pid 2 holds
    no capability (as in round 60's `swSt60`). -/
def swSt62 : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 1, .pushInt 2, .add], env := [], stack := [],
                caps := [.send 0], maxStack := 4 },
              { pid := 2, code := [.pushInt 1, .pushInt 2, .add], env := [], stack := [],
                caps := [], maxStack := 4 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 3, maxEnv := 0, maxStackLimit := 4, maxCaps := 1 }

/-- (1) No request: state unchanged, no wire refusal. -/
example : applyAll 1 [] swSt62 = swSt62 := rfl
example : rejectsW ([] : List EventW) = [] := rfl

/-- (2a) Explicit refusal, out-of-range value: silent in the kernel
    path (identical to no event), visible in the wire model. -/
example : applyAll 1 [.send 1 0 (.nat (2 ^ 64))] swSt62 =
    applyAll 1 [] swSt62 := rfl
example : rejectsW ([.send 1 0 (.nat (2 ^ 64))].map Event.toWire) =
    [.outOfRange] := by decide

/-- (2b) Explicit refusal, no capability: silent in BOTH paths.
    The wire model has no reason code for shared-state failures. -/
example : applyAll 1 [.send 2 0 (.nat 5)] swSt62 =
    applyAll 1 [] swSt62 := rfl
example : rejectsW ([.send 2 0 (.nat 5)].map Event.toWire) = [] := by decide

/-- (3) Missing judgment: a dropped `.send` event collapses to
    case (1) in both paths -- the observable pair (state,
    rejectsW) is identical to "no request". -/
example : (applyAll 1 ([] : List Event) swSt62,
    rejectsW (([] : List Event).map Event.toWire)) =
    (applyAll 1 [] swSt62, rejectsW ([] : List EventW)) := rfl

/-- (4) Normal send: distinguishable in the state, no refusal. -/
example : queueOf (applyAll 1 [.send 1 0 (.nat 5)] swSt62).boxes 0 = [.nat 5] := rfl
example : rejectsW ([.send 1 0 (.nat 5)].map Event.toWire) = [] := by decide
