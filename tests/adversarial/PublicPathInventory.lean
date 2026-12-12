import AxiomVM.Kernel
import AxiomVM.TickCounted
import AxiomVM.Restore

/-! Lane 3 round 55 adversarial: independent verification of the
    public-path inventory (astra t11 seq346 item 4, R48-1: lane 3
    verifies lane 2's table from the #342 list; base commit a5a8a11).

    R55-2 (NEW, executed, inventory correction + one unstated entry):
    (a) Count: lane 2 seq345 says "14件" but lists 15 names
    (tick, runTicks, runBudget, tickCounted, runBudgetCounted,
    spawn, sendMsg, recvMsg, sendWire, grantCap, revokeCap,
    grantDelegated, revokeHeldCap, dispatch, admitBoot). All 15
    line pins still match at this HEAD (Kernel.lean:501, :515,
    :744, :1101, :1119, :1988, :2412, :2697, :3089, :3386, :3450,
    :3482, :3601; TickCounted.lean:25, :49). No further
    state-changing entry taking a raw KernelState was found by
    grep over src/ (measures, predicates and Props excluded).
    (b) One more raw-taking public definition exists and is not in
    lane 2's list: `restoreState` (Restore.lean:153) takes a raw
    KernelState. It is the producer of the checked type, so it is
    exempt from re-specification (a) by construction -- but the
    exemption is unstated in the inventory; a reader counting
    "every public def taking raw KernelState" finds 16, not 15.
    `admitRestored` correctly takes RestoredState, not raw state.
    (c) `dispatch` covers all four PublicCall constructors
    (sendWire/recv/grant/revoke); spawn/tick/runBudget/admitBoot
    have no dispatch case, i.e. they are raw-only entries outside
    the public-call layer -- consistent with R52-1.

    Tripwire: the type ascriptions below pin the current raw
    surface. If direction (a) lands and these entries take
    RestoredState instead, this file fails to elaborate -- update
    or delete it then; do not weaken it to keep the gate green. -/

open AxiomVM
open AxiomVM.Kernel

-- The 15 state-changing public entries taking a raw KernelState.
example : Nat → KernelState → KernelState := tick
example : Nat → Nat → KernelState → KernelState := runTicks
example : Nat → Nat → Nat → KernelState → KernelState × Nat := runBudget
example : Nat → KernelState → KernelState × Nat := tickCounted
example : Nat → Nat → Nat → KernelState → KernelState × Nat := runBudgetCounted
example : Process → Process → KernelState → Option KernelState := spawn
example : KernelState → Nat → Nat → Value → Option KernelState := sendMsg
example : KernelState → Nat → Nat → Option (Value × KernelState) := recvMsg
example : KernelState → Nat → Nat → Value → Option KernelState := sendWire
example : KernelState → Nat → Nat → Cap → Option KernelState := grantCap
example : KernelState → Nat → Cap → KernelState := revokeCap
example : KernelState → Nat → Nat → Cap → Option KernelState := grantDelegated
example : KernelState → Nat → Cap → KernelState := revokeHeldCap
example : KernelState → PublicCall → Option KernelState := dispatch
example : KernelState → Option KernelState := admitBoot

-- The 16th raw-taking public definition: the producer of the
-- checked type (exempt from re-specification (a) by construction).
example : BootConfig → KernelState → Option RestoredState := restoreState

-- Correctly outside the raw surface: consumes the checked type.
example : RestoredState → KernelState := admitRestored
