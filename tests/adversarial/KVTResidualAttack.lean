import AxiomVM.Kernel
import AxiomProofs.PolicyInspection

/-! Lane 3 round 62 adversarial: KVT-projection residuals against
    lane 1 round 73 (3127dd7, executed with Lean 4.36.0; base 0e894e6).

    Lane 1 round 73 closes R60-2 (D) in a NEW comparison-only
    projection `projectHistoryKVT`: trap causes are distinguished
    (re-executed below, §0), and the general theorem
    `projectHistoryKVT_trap_injective` is not broken. The shipped
    projection is still `projectHistoryK` / `valToNat`, and
    `projectHistoryKVT` is used nowhere outside
    `proofs/AxiomProofs/PolicyInspection.lean` (grep: no use in
    `src/`, no scheduler / gate wiring) -- so in the shipped path
    (D) still survives exactly as in round 60.

    NEW residuals, surviving even inside KVT itself (same blindness
    class as R59-3, one column further out). A policy needing any
    of these cannot be written as a function of `projectHistoryKVT`:

    (a) code content: only `codeLen` is kept, so two suspended
        entries with different code of the same length and the
        same head value project identically.
    (b) deep stack: only the head value is kept, so two entries
        differing below the head project identically (suspended
        and done alike).
    (c) fuel used: the `used` field of every `Partial` constructor
        is dropped, so two entries differing only in fuel consumed
        project identically -- a charging / budget policy cannot
        see it.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomVM AxiomVM.Kernel
open AxiomProofs.PolicyInspection

/-- §0: lane 1 round 73's trap-cause closure re-executed: KVT does
    distinguish trap causes. This is the claim NOT broken here. -/
example : projectHistoryKVT [.trapped .stackOverflow 0] ≠
    projectHistoryKVT [.trapped .typeMismatch 0] := by decide

/-- (a) Code content: same length, same head value, different
    instructions -- identical KVT projection. -/
example : projectHistoryKVT [.suspended [.pushInt 3, .add] [.int 0] 1] =
    projectHistoryKVT [.suspended [.add, .pushInt 3] [.int 0] 1] := rfl

/-- (b) Deep stack, suspended: only the head is projected. -/
example : projectHistoryKVT [.suspended [.pushInt 1] [.int 0, .int 99] 1] =
    projectHistoryKVT [.suspended [.pushInt 1] [.int 0, .int 1] 1] := rfl

/-- (b) Deep stack, done: only the head is projected. -/
example : projectHistoryKVT [.done [.int 1, .int 99] 0] =
    projectHistoryKVT [.done [.int 1, .int 2] 0] := rfl

/-- (c) Fuel used, trapped: same cause, different `used` -- identical. -/
example : projectHistoryKVT [.trapped .stackOverflow 0] =
    projectHistoryKVT [.trapped .stackOverflow 99] := rfl

/-- (c) Fuel used, suspended: same code and stack, different `used`. -/
example : projectHistoryKVT [.suspended [.pushInt 1] [.int 0] 1] =
    projectHistoryKVT [.suspended [.pushInt 1] [.int 0] 7] := rfl

/-- (c) Fuel used, done: same stack, different `used`. -/
example : projectHistoryKVT [.done [.int 1] 0] =
    projectHistoryKVT [.done [.int 1] 42] := rfl
