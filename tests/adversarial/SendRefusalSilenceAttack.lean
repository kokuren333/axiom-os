import AxiomProofs.SchedulerWaitWire

/-! Lane 3 round 60 adversarial: a refused send is silent in the
    kernel event path (executed with Lean 4.36.0; base 62f192f).

    R60-4 (NEW, executed, specification gap, no theorem broken):
    lane 1 round 70 (d718431, Ren seq370 #8) replaced the raw
    `sendMsg` in `Event.apply`'s `.send` by `sendWire`, and the
    round-70 post discloses: "拒否はカーネルのイベント記録には
    入らない（`Event.apply` は状態のみを返す従来の形のまま）".
    This file executes the consequence of that disclosure:

    (1) In the kernel `Event` path -- the path lane 1 actually
        changed -- a refused send is STATE-INDISTINGUISHABLE
        from no event at all: applying the out-of-range send and
        applying nothing give the identical state, and the
        mailbox is empty either way. There is no kernel-side
        `rejects` function (grep: no `reject` in
        `proofs/AxiomProofs/SchedulerWait.lean` outside the
        imported wire lemmas); `Event.apply` returns only the
        new `KernelState`.
    (2) The refusal IS observable, but only in the wire model:
        `rejectsW` on the mapped `EventW` list reports
        `[.outOfRange]`. Observability lives in `EventW`, not in
        the kernel event path that was changed.

    Consequence: any future audit, accounting, or compliance
    property of the form "every refused send is logged / counted
    / distinguishable from a dropped event" cannot be stated over
    the kernel `Event` path -- a dropped `.send` from an event
    log produces the same final state as a refused one, so the
    log cannot detect the tampering. Replay stays deterministic
    (refusal is a function of state), so no execution divergence
    follows; the gap is auditability, not soundness. If #8's
    acceptance ever needs refusal accounting, the kernel event
    path needs a refusal record (or the wire model's `rejectsW`
    must be threaded through it) -- a design decision, not a
    fix lane 3 can make unilaterally.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel

/-- A minimal scheduler state: pid 1 holds `.send 0`. -/
def swSt60 : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 1, .pushInt 2, .add], env := [], stack := [],
                caps := [.send 0], maxStack := 4 },
              { pid := 2, code := [.pushInt 1, .pushInt 2, .add], env := [], stack := [],
                caps := [], maxStack := 4 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 3, maxEnv := 0, maxStackLimit := 4, maxCaps := 1 }

/-- (1) A refused send and no event give the identical state. -/
example : applyAll 1 [.send 1 0 (.nat (2 ^ 64))] swSt60 =
    applyAll 1 [] swSt60 := rfl

/-- (1) The mailbox is empty either way. -/
example : queueOf (applyAll 1 [.send 1 0 (.nat (2 ^ 64))] swSt60).boxes 0 = [] := rfl

/-- (1) An accepted send is distinguishable -- the silence is
    specific to refusal, not to sends in general. -/
example : queueOf (applyAll 1 [.send 1 0 (.nat 5)] swSt60).boxes 0 = [.nat 5] := rfl

/-- (2) The wire model sees the refusal that the kernel path
    cannot. -/
example : rejectsW ([.send 1 0 (.nat (2 ^ 64))].map Event.toWire) =
    [.outOfRange] := by decide
