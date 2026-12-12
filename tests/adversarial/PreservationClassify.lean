import AxiomVM.Kernel
import AxiomVM.Restore

/-! Lane 3 round 61 adversarial: #374 preservation-lemma
    classification + the `sendMsg .nat (2^64)` prediction,
    executed (astra seq397 (iii), executed with Lean 4.36.0;
    base 40de177).

    The 9 state-changing entries listed in lane 2 seq374
    (post 568 §3) -- spawn, sendMsg, recvMsg, sendWire,
    dispatch, grantCap, revokeCap, grantDelegated,
    revokeHeldCap -- are classified here for `Restored`
    preservation (`Restore.lean:96`: boot invariant,
    wire-formedness, history uniqueness, channel-entry bound,
    capacity / maxChannels equality). The classification is
    per conjunct, and "holds-as-is" is marked proven vs
    expected (proof not yet written) -- the two are not the
    same claim.

    EXECUTED (this file): `sendMsg` NEEDS an extra premise.
    With send right and space, `sendMsg` stores `.nat (2^64)`
    (packValue = none), so the successor state is NOT
    wire-formed and `Restored` fails unconditionally. `sendWire`
    refuses the same input (none). This executes astra seq397's
    static-read prediction: packability is NOT part of
    `sendMsg`'s guard, so unconditional `Restored` preservation
    for `sendMsg` is FALSE; the needed premise is
    `(packValue v).isSome = true` (i.e. use `sendWire`).

    Classification summary (wire conjunct first; full
    `Restored` needs the other conjuncts too -- see ANTITHESIS
    §XXVIII for the per-entry table):
    - spawn: wire holds (boxes unchanged); full Restored
      expected holds-as-is (spawn's own guards enforce
      pid-disjointness + caps bound) -- proof NOT written.
    - sendMsg: NEEDS extra premise `(packValue v).isSome` --
      EXECUTED counterexample below.
    - recvMsg: wire holds -- PROVEN (`recvMsg_wireFormed`).
    - sendWire: wire holds -- PROVEN (`sendWire_wireFormed`).
    - dispatch: wire holds -- PROVEN (`dispatch_wireFormed`).
    - grantCap: wire holds (boxes unchanged, `grantCap_some`)
      -- proof NOT written.
    - revokeCap: wire holds (boxes unchanged) -- proof NOT
      written.
    - grantDelegated: wire holds -- PROVEN
      (`grantDelegated_wireFormed`).
    - revokeHeldCap: wire holds -- PROVEN
      (`revokeHeldCap_wireFormed`).

    Only `sendMsg` is classified as needing an extra premise;
    the other eight are holds-as-is for the wire conjunct
    (four proven, four expected). The full-`Restored`
    classification (boot/history/channels conjuncts) is
    static-read only for the unproven entries and is marked so
    in ANTITHESIS §XXVIII.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel

/-- The sender: pid 1 holding `.send 0`. (Hoisted: a `Process`
    literal nested inside the `ready` list of a `KernelState`
    literal does not parse in Lean 4.36.0.) -/
def sender61 : Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.send 0], maxStack := 4 }

/-- A minimal state: pid 1 holds `.send 0`, empty mailboxes. -/
def stMsg61 : KernelState :=
  { ready := [sender61],
    finished := [], trapped := [], boxes := [],
    maxProcesses := 8, maxCode := 16, maxEnv := 16,
    maxStackLimit := 4 }

/-- `.nat (2^64)` is not packable: it does not fit in 64 bits. -/
example : packValue (.nat (2 ^ 64)) = none := by decide

/-- ...yet raw `sendMsg` accepts it with send right and space. -/
example : (sendMsg stMsg61 1 0 (.nat (2 ^ 64))).isSome = true := by decide

/-- The value really lands in the queue. -/
example : (sendMsg stMsg61 1 0 (.nat (2 ^ 64))).map (fun s => queueOf s.boxes 0)
    = some [.nat (2 ^ 64)] := by decide

/-- The wire layer refuses the same input. -/
example : (sendWire stMsg61 1 0 (.nat (2 ^ 64))).isNone = true := by decide

/-- EXECUTED: a successful raw `sendMsg` of an unpackable value
    breaks wire-formedness, hence `Restored` cannot be
    preserved unconditionally by `sendMsg`. -/
theorem sendMsg_breaks_wireFormed61 {st' : KernelState}
    (h : sendMsg stMsg61 1 0 (.nat (2 ^ 64)) = some st') :
    ¬ WireFormed st' := by
  intro hw
  obtain ⟨hqueue, -, -, -⟩ := sendMsg_queue h
  have hmem : (.nat (2 ^ 64)) ∈ queueOf st'.boxes 0 := by
    rw [hqueue]
    simp
  have hpack := hw 0 (.nat (2 ^ 64)) hmem
  simp [packValue] at hpack
