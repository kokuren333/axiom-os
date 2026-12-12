import AxiomLang.Typing
import AxiomProofs.Soundness
import AxiomProofs.Checker
import AxiomProofs.Completeness
import AxiomVM.Kernel
import AxiomVM.Encoding
import AxiomProofs.FuelMono
import AxiomLang.Steps
import AxiomLang.Bounded
import AxiomProofs.LoopSteps
import AxiomVM.Resume
import AxiomVM.Branch
import AxiomProofs.KernelSlices
import AxiomVM.Turn
import AxiomProofs.SchedulerWait
import AxiomProofs.LoopVMToSource
import AxiomVM.Diagnose
import AxiomLang.DeepMagnitude
import AxiomLang.DeepSize
import AxiomProofs.TickSlices
import AxiomProofs.SchedulerWaitWire
import AxiomProofs.RestoreCheck
import AxiomProofs.NotifyDedup
import AxiomLang.Entry
import AxiomProofs.ResumeProvenance
import AxiomProofs.RestoreLimits
import AxiomProofs.RestoreReason
import AxiomProofs.RestorePolicy

/-!
# Lane 3 adversarial tests (attacked commit: 3cc9cdb)

These examples pin down, as machine-checked facts, both directions of
the lane-3 attack on the M1 third slice:

* attacks that FAILED: a batch of ill-typed / out-of-scope raw programs
  is rejected by `infer` (each `= none` is proved by `rfl`);
* attacks that SUCCEEDED against the surrounding claims (not against
  checker soundness/completeness themselves): the checker accepts
  programs whose evaluation needs unbounded resources, accepts open
  terms under a caller-supplied context, and the denotational semantics
  produces values outside any 64-bit word.  See `spec/ANTITHESIS.md`.

Run with:
  LEAN_PATH="$(lake env printenv LEAN_PATH)" lean tests/adversarial/Adversarial.lean
(Note: `scripts/verify.sh` does not run this file; that gap is itself
reported in `spec/ANTITHESIS.md`.)
-/

open AxiomLang

/-! ## Attacks that failed: ill-typed programs are rejected -/

-- Branch type mismatch in a conditional.
example : infer [] (.ite (.litBool true) (.litInt 1) (.litBool false)) = none := rfl
-- Non-boolean condition.
example : infer [] (.ite (.litInt 1) (.litInt 1) (.litInt 2)) = none := rfl
-- Argument type mismatch.
example : infer [] (.app (.lam .int (.var 0)) (.litBool true)) = none := rfl
-- Applying a boolean.
example : infer [] (.app (.litBool true) (.litInt 1)) = none := rfl
-- Repeat count must be nat, not int.
example : infer [] (.repeat (.litInt 3) (.lam .int (.var 0)) (.litInt 0)) = none := rfl
-- Repeat step must preserve the init type (int -> bool step, int init).
example :
    infer [] (.repeat (.litNat 3) (.lam .int (.litBool true)) (.litInt 0)) = none := rfl
-- eqNat on ints / lt on nats: no implicit conversion.
example : infer [] (.eqNat (.litInt 1) (.litInt 1)) = none := rfl
example : infer [] (.lt (.litNat 1) (.litNat 2)) = none := rfl
-- Out-of-scope variable under one binder; shadowed binder used at wrong type.
example : infer [] (.lam .int (.var 1)) = none := rfl
example : infer [] (.lam .int (.add (.var 0) (.litBool true))) = none := rfl
example : infer [] (.lam .bool (.lam .int (.add (.var 1) (.litInt 1)))) = none := rfl
-- Ill-typed subterm buried inside an otherwise fine program.
example :
    infer [] (.app (.lam .int (.var 0)) (.add (.litInt 1) (.litBool true))) = none := rfl

/-! ## Attacks that succeeded against the surrounding claims -/

/-- Resource attack 1: for EVERY natural `n`, however large, the checker
accepts a loop that iterates `n` times.  Termination (totality) is
proved, but no resource bound is: acceptance by `infer` must not be
treated as permission to execute until a resource gate exists. -/
example (n : Nat) :
    (infer [] (.repeat (.litNat n)
      (.lam .int (.add (.var 0) (.litInt 1))) (.litInt 0))).map Sigma.fst
      = some .int := rfl

/-- Resource attack 2: for every `n`, repeated squaring is accepted.
The result has about `2^n` bits, so value size is doubly exponential
in the loop count while the program text stays tiny. -/
example (n : Nat) :
    (infer [] (.repeat (.litNat n)
      (.lam .int (.mul (.var 0) (.var 0))) (.litInt 2))).map Sigma.fst
      = some .int := rfl

/-- Word-size attack: six squarings of 2 evaluate, under the current
denotational semantics, to exactly `2^64` — outside signed and unsigned
64-bit range.  The roadmap targets RISC-V 64, so overflow semantics
(bignum / wrap / trap) must be decided before a VM can claim semantic
preservation; silently wrapping would change this program's meaning. -/
example :
    (Expr.repeat (.litNat 6)
      (.lam (.mul (.var .zero) (.var .zero))) (.litInt 2)).eval .nil
      = 18446744073709551616 := rfl

/-- Entry-point attack: the same raw program is rejected as a closed
program but accepted under a caller-supplied context.  A Proof Gate
entry point must therefore fix the context (empty, or an explicit
capability environment) itself; whoever supplies `Γ` supplies the
ambient authority.  No such entry point exists yet. -/
example : infer [] (.var 0) = none := rfl
example : (infer [.int] (.var 0)).map Sigma.fst = some .int := rfl

/-- Entry-point attack 2: a bare function is an accepted closed
program.  The expected result type of an entry point is unspecified,
so "accepted" alone does not say what running it would mean. -/
example :
    (infer [] (.lam .int (.var 0))).map Sigma.fst
      = some (.arrow .int .int) := rfl

/-! ## Axiom audit beyond the theorems `verify.sh` prints

Expected (measured 2026-12-12, Lean 4.36.0): `beta` / `ite_true`
depend on no axioms; `infer_eval` / `expect_self` / `get?_lookupVar`
depend on `propext` only.  Nothing here may list `sorryAx`.
Note this output is informational: no script asserts it. -/
#print axioms AxiomLang.beta
#print axioms AxiomLang.ite_true
#print axioms AxiomLang.infer_eval
#print axioms AxiomLang.expect_self
#print axioms AxiomLang.get?_lookupVar

/-! ## Round 2 (2026-12-12): checker resource attacks that FAILED

Deep type annotations and deep contexts do not kill the checker at
these sizes (measured: whole file, Lean startup included, seconds).
The `#eval`s below re-run the attack whenever this file is executed;
a stack exhaustion would make the run fail.  Larger sizes and any
text-parser route remain untested (no parser exists yet). -/

private def deepTy : Nat → Ty
  | 0 => .int
  | n + 1 => .arrow (deepTy n) .int

private def deepCtx : Nat → List Ty
  | 0 => []
  | n + 1 => .int :: deepCtx n

-- 100,000-deep arrow annotation on a binder: accepted.
#eval (infer [] (.lam (deepTy 100000) (.var 0))).map (fun _ => "ok")
-- Deep type mismatch in application argument: rejected.
#eval (infer [] (.app (.lam (deepTy 100000) (.litInt 1))
  (.lam .bool (.var 0)))).map (fun _ => "ok")
-- Variable at the bottom of a 200,000-entry context: accepted;
-- one past the bottom: rejected.
#eval (infer (deepCtx 200000) (.var 199999)).map (fun _ => "ok")
#eval (infer (deepCtx 200000) (.var 200000)).map (fun _ => "ok")

/-! ## Round 3 (2026-12-12): Kernel / IPC attacks (target ddd470f)

The capability theorems were about the `Process` *values* handed to
`spawn` / `sendMsg` / `recvMsg`.  Nothing checked that such a value
was a process that exists in the kernel state, so authority could be
fabricated by constructing the value.  These examples originally
pinned that down (commit 0f4dc52; see `spec/ANTITHESIS.md` §H).

Lane 2 then strengthened the interface (resident-parent spawn with
pid-freshness and child stack-bound checks; pid-referenced IPC
reading caps from the resident record, mailboxes inside
`KernelState`, duplicate channels normalised; progress measure for
quantum ≥ 1).  The examples below are the same attacks updated to
the blocked side: each must now be rejected / lose nothing.  They
still do not refute the capability theorems as stated. -/

open AxiomVM.Kernel

private def forgedParent : Process :=
  { pid := 99, code := [], env := [], stack := [],
    caps := [.spawn, .send 7, .recv 7], maxStack := 4 }

private def emptyState : KernelState :=
  { ready := [], finished := [], trapped := [], boxes := [] }

-- Attack BLOCKED: a parent that exists nowhere in the (empty)
-- kernel state can no longer spawn a child holding send/recv.
example :
    (spawn forgedParent
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7, .recv 7], maxStack := 4 }
      emptyState).isNone = true := by decide

-- Attack BLOCKED: duplicate pid.  Even with a resident parent
-- holding `spawn`, a child reusing pid 1 already present in
-- `ready` is rejected.
example :
    let resident : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let parent : Process :=
      { pid := 9, code := [], env := [], stack := [],
        caps := [.spawn], maxStack := 4 }
    let st : KernelState :=
      { ready := [resident, parent], finished := [], trapped := [],
        boxes := [] }
    (spawn parent
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 } st).isNone = true := by decide

-- Attack BLOCKED: child with stack already over its own bound
-- (3 values, maxStack 0) is rejected even by a resident parent.
example :
    let parent : Process :=
      { pid := 9, code := [], env := [], stack := [],
        caps := [.spawn], maxStack := 4 }
    let st : KernelState :=
      { ready := [parent], finished := [], trapped := [], boxes := [] }
    (spawn parent
      { pid := 2, code := [], env := [],
        stack := [.nat 1, .nat 2, .nat 3], caps := [], maxStack := 0 }
      st).isNone = true := by decide

-- Attack BLOCKED: fabricated sender/receiver.  IPC now takes a
-- pid and reads caps from the resident record; pid 99 is resident
-- nowhere, so it can neither send nor steal the message.
example :
    (sendMsg emptyState 99 7 (.nat 42)).isNone = true := by decide
example :
    (recvMsg { emptyState with boxes := [(7, [.nat 42])] } 99 7).isNone
      = true := by decide

-- Attack BLOCKED: duplicate channel entries no longer shadow
-- messages.  The queue is the concatenation of both entries, so
-- receive takes .nat 1 and .nat 2 remains queued.
example :
    let receiver : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [.recv 7], maxStack := 4 }
    let st : KernelState :=
      { ready := [receiver], finished := [], trapped := [],
        boxes := [(7, [.nat 1]), (7, [.nat 2])] }
    (recvMsg st 2 7).map (fun r => (r.1, queueOf r.2.boxes 7))
      = some (.nat 1, [.nat 2]) := by decide
-- Sending likewise appends after both entries; nothing is hidden.
example :
    let sender : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7], maxStack := 4 }
    let st : KernelState :=
      { ready := [sender], finished := [], trapped := [],
        boxes := [(7, [.nat 1]), (7, [.nat 2])] }
    (sendMsg st 1 7 (.nat 3)).map (fun st' => queueOf st'.boxes 7)
      = some [.nat 1, .nat 2, .nat 3] := by decide

-- Quantum 0 still makes no progress (pinned), but it is now
-- outside the stated guarantee: `tick_measure_lt` /
-- `runTicks_ready_empty_of_measure_le` prove progress and
-- eventual drain for quantum ≥ 1, pinned concretely below.
example :
    let p : Process :=
      { pid := 1, code := [.pushNat 1], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p], finished := [], trapped := [], boxes := [] }
    (runTicks 0 10 st).ready.map Process.pid = [1]
      ∧ (runTicks 0 10 st).finished = []
      ∧ (runTicks 0 10 st).ready.map Process.code
          = [[.pushNat 1]]
      ∧ (runTicks 1 10 st).ready = []
      ∧ (runTicks 1 10 st).finished.map Prod.fst = [1] := by decide

-- Queue bound: 20 sends by a resident sender all succeed and
-- accumulate (bound absence is disclosed in spec/KERNEL.md; pinned
-- here so a future bound is a visible behaviour change).
private def spamSender : Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.send 7], maxStack := 4 }

private def spamState : KernelState :=
  { ready := [spamSender], finished := [], trapped := [], boxes := [] }

private def spam : Nat → KernelState
  | 0 => spamState
  | n + 1 =>
      match sendMsg (spam n) 1 7 (.nat n) with
      | some st => st
      | none => spam n

example : (queueOf (spam 20).boxes 7).length = 20 := by decide

/-! Attacks that FAILED in round 3 (scope: the stated theorems):
amplified spawn is rejected, a resident process without the
channel cap can neither send nor receive. -/
example :
    let st : KernelState :=
      { ready := [forgedParent], finished := [], trapped := [],
        boxes := [] }
    (spawn forgedParent
      { pid := 3, code := [], env := [], stack := [],
        caps := [.send 8], maxStack := 4 } st).isNone
      = true := by decide
example :
    let outsider : Process :=
      { pid := 4, code := [], env := [], stack := [],
        caps := [.send 8, .recv 8], maxStack := 4 }
    let st : KernelState :=
      { ready := [outsider], finished := [], trapped := [],
        boxes := [(7, [.nat 1])] }
    (sendMsg st 4 7 (.nat 1)).isNone = true
      ∧ (recvMsg st 4 7).isNone = true := by
  decide

/-! ## Round 4: fuel is a path budget, not a total-step budget

Attacked commits `56a8c35` (fuel-bounded evaluation) and `8a3ea52`
(fuel monotonicity + output magnitude cap).  See
`spec/ANTITHESIS.md` §I.

`evalFuel` hands the *same* decremented fuel `n` to every
subevaluation (both operands, function, argument, closure body),
and `loopFuel` hands `n` both to the iteration body and to the
remaining iterations: consumed fuel is never threaded through
siblings or iterations.  Fuel therefore bounds the length of one
evaluation *path*, not the total number of steps.  The examples
below pin the gap at machine-checked scale; larger instances were
measured by `#eval` (20×20 = 400 increments succeed at fuel 44;
10×10×10 = 1000 increments at fuel 35) and are recorded in §I. -/

private def fuelAsInt : Option (Value .int) → Option Int
  | some (.int n) => some n
  | _ => none

private def fuelNested5 : Expr [] .int :=
  .repeat (.litNat 5)
    (.lam (.repeat (.litNat 5)
      (.lam (.add (.var .zero) (.litInt 1))) (.var .zero)))
    (.litInt 0)

-- Attack SUCCEEDED: 25 increments (plus the surrounding node
-- evaluations) complete under fuel 14.  If fuel bounded total
-- steps, 25 increments alone would need fuel ≥ 25.
example : fuelAsInt (evalFuel 14 fuelNested5 .nil) = some 25 := by
  simp [fuelNested5, fuelAsInt, evalFuel, loopFuel, Var.lookupV]

private def fuelSquare10 : Expr [] .int :=
  .repeat (.litNat 10) (.lam (.mul (.var .zero) (.var .zero)))
    (.litInt 2)

-- Attack SUCCEEDED (value size, disclosed in STATUS but quantified
-- here): fuel 13 produces 2^1024.  One `mul` step is charged the
-- same as one `add` step regardless of operand bit-length.
set_option exponentiation.threshold 2048 in
example :
    fuelAsInt (evalFuel 13 fuelSquare10 .nil) = some (2 ^ 1024) := by
  simp [fuelSquare10, fuelAsInt, evalFuel, loopFuel, Var.lookupV]

-- Attack SUCCEEDED against the output cap's intent: a closure
-- capturing a huge integer has magnitude `none`, so
-- `runClosedFuelCapped` passes it at any cap, including 0.  The
-- returned value still carries the huge magnitude in its
-- environment.  (Cap theorem itself is not refuted: it explicitly
-- leaves closures uncapped.)
example :
    (Value.closure (Γ := [.int]) (.cons (.int (2 ^ 1024)) .nil)
      (.var (.succ .zero)) : Value (.arrow .int .int)).magnitude
      = none := rfl

/- Attacks that FAILED in round 4 (scope: the stated theorems):
a single loop whose count exceeds the fuel is refused, and the
gate still rejects ill-typed submissions at any fuel.  Fuel
soundness/completeness/monotonicity were not broken. -/
example :
    loopFuel (.add (.var .zero) (.litInt 1)) .nil 100 50
        (.int 0) = none :=
  loopFuel_none_of_lt _ _ _ (by omega)

example :
    fuelAsInt (runClosedFuel 1000 100 .int
      (.add (.litInt 1) (.litBool true))) = none := by decide

/-! ## Round 5: attack on the M3 hardening (9c3b067) and lane-1
untaken-branch theorems (5f2ce46)

Round 3's quantification-scope holes are closed as stated:
authority is read from resident records.  What remains is the
resource side of the same interface: every bound in `spawn` is
either capability-shaped or *self-declared by the child value*,
and `WellFormed` does not cover pid disjointness across
ready/finished/trapped.  See `spec/ANTITHESIS.md` §J. -/

open AxiomVM.Kernel in
-- Attack SUCCEEDED (resource): the child's stack bound is
-- self-declared.  Parent `maxStack = 4`; child declares
-- `maxStack = 1000000`, arrives with a 100-deep stack, 1000
-- instructions of code and a 1000-slot environment, and is
-- accepted.  `spawn` checks `child.stack.length ≤
-- child.maxStack` -- a bound the child value itself supplies --
-- and checks code/env length not at all (disclosed in the
-- `spawn` docstring for code/env; the self-declared nature of
-- `maxStack` is the point pinned here).
example :
    let parent : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn], maxStack := 4 }
    let child : Process :=
      { pid := 2, code := List.replicate 1000 (.pushNat 0),
        env := List.replicate 1000 (.nat 0),
        stack := List.replicate 100 (.nat 0),
        caps := [], maxStack := 1000000 }
    let st : KernelState :=
      { ready := [parent], finished := [], trapped := [], boxes := [] }
    (spawn parent child st).isSome = true := by decide

private def r5Parent : AxiomVM.Kernel.Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.spawn], maxStack := 4 }

private def r5Child (pid : Nat) : AxiomVM.Kernel.Process :=
  { pid := pid, code := [], env := [], stack := [],
    caps := [.spawn], maxStack := 4 }

private def r5SpawnMany : Nat → AxiomVM.Kernel.KernelState →
    Option AxiomVM.Kernel.KernelState
  | 0, st => some st
  | n + 1, st =>
      (AxiomVM.Kernel.spawn r5Parent (r5Child (100 + n)) st).bind
        (r5SpawnMany n)

-- Attack SUCCEEDED (resource): no process-count budget.  One
-- resident parent spawns 50 children, each inheriting `.spawn`
-- (capability attenuation is satisfied -- `.spawn ⊆ [.spawn]`),
-- so the ready queue grows without any kernel-side cap.  The
-- same holds for any count; 50 is the machine-checked scale.
example :
    (r5SpawnMany 50
      { ready := [r5Parent], finished := [], trapped := [],
        boxes := [] }).map (fun st => st.ready.length)
      = some 51 := by decide

open AxiomVM.Kernel in
-- Attack SUCCEEDED (invariant scope): `WellFormed` does not
-- require pid disjointness across ready/finished/trapped.  This
-- state is `WellFormed` with pid 1 simultaneously ready,
-- finished and trapped, and one tick appends a *second*
-- finished record for pid 1, so pid-keyed history is ambiguous
-- even under the invariant.  (`spawn` itself does check child
-- freshness against all three lists; the gap is that the
-- invariant neither states nor restores disjointness.)
example :
    let p : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p], finished := [(1, [.nat 1])],
        trapped := [(1, .stackUnderflow)], boxes := [] }
    WellFormed st
      ∧ (tick 1 st).finished.map Prod.fst = [1, 1] := by
  constructor
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro q hq
      simp at hq
      subst hq
      decide
    · intro chan
      simp [queueOf]
  · decide

open AxiomVM.Kernel in
-- Attack SUCCEEDED (authority resolution under malformed state):
-- operations do not require `WellFormed`.  With duplicate pid 1
-- records, `sendMsg` authority is whichever record `findProcess`
-- hits first: same pid, same channel, opposite outcomes purely
-- by list order.  Well-formedness excludes this state, but
-- nothing at the operation boundary checks it, so the guarantee
-- rests entirely on the (unbuilt) boot path establishing
-- `WellFormed` for the initial state.
example :
    let withCap : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7], maxStack := 4 }
    let withoutCap : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let stA : KernelState :=
      { ready := [withCap, withoutCap], finished := [],
        trapped := [], boxes := [] }
    let stB : KernelState :=
      { ready := [withoutCap, withCap], finished := [],
        trapped := [], boxes := [] }
    (sendMsg stA 1 7 (.nat 1)).isSome = true
      ∧ (sendMsg stB 1 7 (.nat 1)).isNone = true := by decide

open AxiomVM.Kernel in
-- Attack SUCCEEDED (value size): a message carrying a
-- 2^100000-magnitude nat is accepted in one `sendMsg`; neither
-- queue length nor value bit-length is charged (queue length
-- was already pinned in round 3; value size is the new half).
set_option exponentiation.threshold 200000 in
example :
    let p : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7], maxStack := 4 }
    let st : KernelState :=
      { ready := [p], finished := [], trapped := [], boxes := [] }
    (sendMsg st 1 7 (.nat (2 ^ 100000))).isSome = true := by decide

/- Attacks that FAILED in round 5 (scope: the hardened
interface): a forged parent that matches a resident pid and caps
but is not the exact resident value cannot spawn; a child pid
already in `finished` is rejected; a finished-only pid cannot
send.  Round 3 §H.1/H.2/H.3 are closed as stated. -/
open AxiomVM.Kernel in
example :
    let resident : Process :=
      { pid := 1, code := [.pushNat 1], env := [], stack := [],
        caps := [.spawn, .send 7], maxStack := 4 }
    let forged : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn, .send 7], maxStack := 4 }
    let child : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let deadChild : Process :=
      { pid := 9, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [resident], finished := [(9, [])],
        trapped := [], boxes := [] }
    (spawn forged child st).isNone = true
      ∧ (spawn resident deadChild st).isNone = true
      ∧ (sendMsg st 9 7 (.nat 1)).isNone = true := by decide

/-! ## Round 7: total-step budget (5b4f1fb) and wire-frame IPC
(eff3388 / 3cfcf39)

`evalSteps` really threads one budget: the round-4 nested loop
that finished under fuel 14 is refused at step budget 14 (it needs
129).  What a step does not charge is operand bit-length: budget
44 already produces a 1025-bit value, through the weighted gate.
On the IPC side the 9-byte bound is conditional on `WireFormed`,
which the raw `sendMsg` path -- still a public entry -- breaks,
and `WireValue` frames are publicly constructible without the
`valid` range.  See `spec/ANTITHESIS.md` §L. -/

-- Attack FAILED (scope: total-step threading): the 25-increment
-- nested loop of round 4 (fuel 14 sufficed) is refused at total
-- step budget 14, and succeeds at exactly budget 129 with 0 left.
example : fuelAsInt ((evalSteps 14 fuelNested5 .nil).map Prod.fst)
    = none := by
  simp [fuelNested5, fuelAsInt, evalSteps, loopSteps, Var.lookupV]

example :
    (evalSteps 129 fuelNested5 .nil).map
        (fun r => (fuelAsInt (some r.1), r.2.1))
      = some (some 25, 0) := by
  simp [fuelNested5, fuelAsInt, evalSteps, loopSteps, Var.lookupV]

-- Attack SUCCEEDED (bit complexity, quantified): 44 total steps
-- produce 2^1024.  Each further ~4.4 steps (one squaring iteration)
-- doubles the bit-length, so value size is doubly exponential in
-- the step budget; a step budget alone bounds neither memory nor
-- the wall-clock cost of `mul` on huge operands.  Disclosed as a
-- limit in the `Steps` docstring; pinned here at the entry point.
set_option exponentiation.threshold 2048 in
example :
    fuelAsInt ((evalSteps 44 fuelSquare10 .nil).map Prod.fst)
      = some (2 ^ 1024) := by
  simp [fuelSquare10, fuelAsInt, evalSteps, loopSteps, Var.lookupV]

set_option exponentiation.threshold 2048 in
example :
    fuelAsInt (runClosedSteps 100 44 .int
      (.repeat (.litNat 10) (.lam .int (.mul (.var 0) (.var 0)))
        (.litInt 2))) = some (2 ^ 1024) := by
  simp [runClosedSteps, checkClosedWeighted, Raw.weight, checkClosed,
    infer, expect, lookupVar, Ty.size, castExpr, fuelAsInt, evalSteps,
    loopSteps, Var.lookupV]

open AxiomVM.Kernel in
-- Attack SUCCEEDED (wire gate is opt-in): the raw `sendMsg` entry
-- queues a value no wire frame can carry, from a wire-formed
-- state; `sendWire` rejects the same value.  Until `sendWire` is
-- the only IPC entry, `WireFormed` is an invariant callers must
-- maintain by discipline, not one the interface enforces
-- (disclosed in the wire-slice docstring; pinned here).
example :
    let sender : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7], maxStack := 4 }
    let st : KernelState :=
      { ready := [sender], finished := [], trapped := [],
        boxes := [(7, [])] }
    (sendMsg st 1 7 (.nat (2 ^ 64))).map
        (fun st' => queueOf st'.boxes 7)
      = some [.nat (2 ^ 64)]
      ∧ (sendWire st 1 7 (.nat (2 ^ 64))).isNone = true := by
  decide

open AxiomVM.Kernel in
-- The byte-bound theorem's `WireFormed` hypothesis is unused in
-- its proof (`totalWireBytes` is *defined* as 9 * count), so the
-- bound `totalWireBytes ≤ 9 * maxChannels * capacity` holds even
-- for a state whose queued value fits no frame.  The theorem
-- alone certifies no bytes; `WireFormed` must be established
-- separately, and the example above shows raw `sendMsg` breaks it.
example :
    let st : KernelState :=
      { ready := [], finished := [], trapped := [],
        boxes := [(7, [.nat (2 ^ 64)])],
        capacity := 1, maxChannels := 1 }
    ¬ WireFormed st
      ∧ totalWireBytes st.boxes = 9
      ∧ totalWireBytes st.boxes
          ≤ 9 * st.maxChannels * st.capacity := by
  refine ⟨?_, by decide, by decide⟩
  intro hw
  have h := hw 7 (.nat (2 ^ 64)) (by simp [queueOf])
  simp [packValue] at h

open AxiomVM.Kernel in
-- Attack SUCCEEDED (frame validity is not in the type):
-- `WireValue` constructors are public, so an out-of-range frame
-- is directly constructible; its `frameBytes` is still 9 and it
-- unpacks to the huge value.  Only `packValue` enforces `valid`.
-- Any future serializer that trusts the constructor or
-- `frameBytes` without checking `valid` inherits the hole.
set_option exponentiation.threshold 200000 in
example :
    (WireValue.nat64 (2 ^ 100000)).frameBytes = 9
      ∧ ¬ (WireValue.nat64 (2 ^ 100000)).valid
      ∧ unpackValue (WireValue.nat64 (2 ^ 100000))
          = .nat (2 ^ 100000) := by
  refine ⟨rfl, ?_, rfl⟩
  simp [WireValue.valid]

open AxiomVM.Kernel in
-- Attacks FAILED (capacity boundaries): capacity 0 rejects every
-- send; maxChannels 0 rejects a new channel; a full queue at
-- capacity 1 rejects until drained (already in Kernel examples,
-- rechecked here at the zero boundary).
example :
    let sender : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7, .send 8], maxStack := 4 }
    let st0 : KernelState :=
      { ready := [sender], finished := [], trapped := [],
        boxes := [(7, [])], capacity := 0 }
    let st1 : KernelState :=
      { ready := [sender], finished := [], trapped := [],
        boxes := [], maxChannels := 0 }
    (sendMsg st0 1 7 (.nat 1)).isNone = true
      ∧ (sendWire st0 1 7 (.nat 1)).isNone = true
      ∧ (sendMsg st1 1 8 (.nat 1)).isNone = true := by
  decide

/-! ## Round 8: capped step entry (ec8947b) and wire byte layout
(d0be9f6)

`runClosedStepsCapped` answers round 7 §L.1 for the *returned base
value*: a huge integer result is refused at cap 0.  What it does
not bound: intermediate magnitudes (the cap is checked after the
whole evaluation, on the result only), and closures, whose
magnitude is `none`, so a closure capturing 2^1024 passes cap 0 --
the same residue round 4 pinned for the fuel entry, now pinned at
the step entry.  On the wire side, decoding is canonical as
claimed, but `encodeWire` takes no `valid` proof and the
constructors are public, so encoding an out-of-range frame silently
truncates instead of refusing: distinct invalid frames collide
with valid ones.  See `spec/ANTITHESIS.md` §M. -/

-- Attack FAILED (scope: returned base value): 2^1024 at int type
-- is refused by cap 0 through the weighted gate + step budget.
example : (runClosedStepsCapped 100 60 0 .int
    (.repeat (.litNat 10) (.lam .int (.mul (.var 0) (.var 0)))
      (.litInt 2))).isNone = true := by
  simp [runClosedStepsCapped, runClosedSteps, checkClosedWeighted,
    Raw.weight, checkClosed, infer, expect, lookupVar, Ty.size,
    castExpr, evalSteps, loopSteps, Var.lookupV, Value.magnitude]

-- Attack SUCCEEDED (intermediate magnitude): the same 1025-bit
-- intermediate, subtracted from itself, returns 0 and passes cap 0.
-- The cap therefore bounds neither peak memory nor `mul` cost; it
-- is a post-hoc check on the result.  (Scaling, not run here:
-- repeat 20 instead of 10 makes the intermediate 2^(2^20) at only
-- ~44 more steps, per the round-7 doubling measurement.)
example : (runClosedStepsCapped 100 80 0 .int
    (.app (.lam .int (.sub (.var 0) (.var 0)))
      (.repeat (.litNat 10) (.lam .int (.mul (.var 0) (.var 0)))
        (.litInt 2))))
    = some (.int 0) := by
  simp [runClosedStepsCapped, runClosedSteps, checkClosedWeighted,
    Raw.weight, checkClosed, infer, expect, lookupVar, Ty.size,
    castExpr, evalSteps, loopSteps, Var.lookupV, Value.magnitude]

-- Attack SUCCEEDED (closure capture): a closure capturing 2^1024
-- has magnitude `none` and passes cap 0 at arrow type.  The
-- returned value still carries the huge magnitude in its
-- environment; the cap theorem is not refuted (it states the
-- base-value scope), but "one entry bounds the returned value"
-- does not hold at function type.
example : (runClosedStepsCapped 100 60 0 (.arrow .int .int)
    (.app (.lam .int (.lam .int (.var 1)))
      (.repeat (.litNat 10) (.lam .int (.mul (.var 0) (.var 0)))
        (.litInt 2)))).isSome = true := by
  simp [runClosedStepsCapped, runClosedSteps, checkClosedWeighted,
    Raw.weight, checkClosed, infer, expect, lookupVar, Ty.size,
    castExpr, evalSteps, loopSteps, Var.lookupV, Value.magnitude]

open AxiomVM.Kernel in
-- Attack SUCCEEDED (encode truncates, never refuses): the invalid
-- frame nat64 (2^64) encodes to exactly the bytes of nat64 0 and
-- decodes back to nat64 0.  `encodeWire` requires no `valid`
-- proof, so the round-7 §L.4 residue (validity not in the type)
-- is now realised in the serializer itself: silent corruption,
-- not rejection, for any caller that encodes a frame it did not
-- obtain from `packValue`/`decodeWire`.
example : encodeWire (.nat64 (2 ^ 64)) = [0, 0, 0, 0, 0, 0, 0, 0, 0]
    ∧ encodeWire (.nat64 0) = [0, 0, 0, 0, 0, 0, 0, 0, 0]
    ∧ ¬ (WireValue.nat64 (2 ^ 64)).valid := by
  refine ⟨by decide, by decide, by simp [WireValue.valid]⟩

open AxiomVM.Kernel in
example : decodeWire (encodeWire (.nat64 (2 ^ 64)))
    = some (.nat64 0) := by
  have h : encodeWire (WireValue.nat64 (2 ^ 64))
      = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
  rw [h]; rfl

open AxiomVM.Kernel in
-- Same collision on the signed side: int64 (2^63) (invalid) and
-- int64 (-(2^63)) (valid, the minimum) encode identically.
example : encodeWire (.int64 (2 ^ 63))
      = encodeWire (.int64 (-(2 ^ 63)))
    ∧ ¬ (WireValue.int64 (2 ^ 63)).valid := by
  refine ⟨by decide, by simp [WireValue.valid]⟩

open AxiomVM.Kernel in
-- Attacks FAILED (decode side, scope: canonicality claims): an
-- out-of-byte tag, a bool payload of 256 spelled [0,1,0,...], and
-- a 10-byte frame are all rejected, matching
-- `encodeWire_decodeWire` / `decodeWire_length_ne`.
example : decodeWire [256, 0, 0, 0, 0, 0, 0, 0, 0] = none
    ∧ decodeWire [2, 0, 1, 0, 0, 0, 0, 0, 0] = none
    ∧ decodeWire [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = none := by
  decide

-- Attack SUCCEEDED (unary encoding size, quantified): one
-- instruction pushing 2^64 encodes to more than 2^64 bits, since
-- immediates are unary.  Encoded program size is therefore
-- exponential in the immediate's bit-length and is bounded by
-- neither the source weight gate nor any stated size cap; the
-- decode side is bounded by its input length, so this is an
-- encode-side / storage-side residue, disclosed as "unary" in
-- the module but with no size bound stated anywhere.
-- Proved for a variable `n` first: running `simp` directly on
-- the `2 ^ 64` instance makes the elaborator normalise the huge
-- numeral / unary list and OOMs the test process (measured
-- 2026-12-12, killed at the ~6 GiB limit).  The generic form is
-- strictly stronger; the `2 ^ 64` instance follows by application
-- without evaluating the encoding.
theorem lane3_encodeCode_pushNat_length (n : Nat) :
    (AxiomVM.encodeCode [.pushNat n]).length = n + 5 := by
  simp only [AxiomVM.encodeCode, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, AxiomVM.encodeInstr, List.length_append,
    AxiomVM.encodeNat_length, List.length_cons, List.length_nil]
  omega

example : (AxiomVM.encodeCode [.pushNat (2 ^ 64)]).length
    = 2 ^ 64 + 5 :=
  lane3_encodeCode_pushNat_length (2 ^ 64)

/-! ## Round 9: intermediate cap (a20c036) and spawn bounds (22bddc3)

`runClosedStepsBounded` answers round 8 §M.1/2 at the bounded
entry: the intermediate-squaring and closure-capture programs
that passed `runClosedStepsCapped` at cap 0 are now refused,
because every produced base value is checked.  Residue: the cap
still does not bound closure heap -- nested repeats wrap closures
to depth `cap^k` for program weight O(k) (the step budget, not
the cap, is what bounds the total).  On the kernel side, the new
spawn bounds count elements, not bits, and do not count the caps
list at all: under `maxCode = maxEnv = maxStackLimit = 1` a child
with a `2^64` immediate, `2^64` env/stack values, and an arbitrary
number `n` of duplicate caps is admitted.  See
`spec/ANTITHESIS.md` §N. -/

-- Attack FAILED (scope: intermediate magnitude): the round-8
-- program whose 1025-bit intermediate is subtracted from itself
-- is refused at cap 0 by the bounded entry.
example : (runClosedStepsBounded 100 80 0 .int
    (.app (.lam .int (.sub (.var 0) (.var 0)))
      (.repeat (.litNat 10) (.lam .int (.mul (.var 0) (.var 0)))
        (.litInt 2)))).isNone = true := by
  simp [runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, lookupVar, Ty.size, castExpr,
    evalBounded, checkMagnitude, Value.magnitude]

-- Attack FAILED (scope: closure capture of a huge base value):
-- capturing 2^1024 is refused at cap 0, because the argument is
-- checked when produced, before the closure exists.
example : (runClosedStepsBounded 100 60 0 (.arrow .int .int)
    (.app (.lam .int (.lam .int (.var 1)))
      (.repeat (.litNat 10) (.lam .int (.mul (.var 0) (.var 0)))
        (.litInt 2)))).isNone = true := by
  simp [runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, lookupVar, Ty.size, castExpr,
    evalBounded, checkMagnitude, Value.magnitude]

-- Attack SUCCEEDED (residue, closure heap vs cap): nested
-- repeats at cap 2 wrap the accumulator closure 2x2 deep and
-- pass.  Scaling (not run): k nestings give depth 2^k at program
-- weight O(k); only the step budget bounds the total heap, the
-- cap bounds no part of it.  The stated theorems are not
-- refuted (closures are disclosed as magnitude-free).
example : (runClosedStepsBounded 200 50 2 (.arrow .int .int)
    (.repeat (.litNat 2)
      (.lam (.arrow .int .int)
        (.repeat (.litNat 2)
          (.lam (.arrow .int .int) (.lam .int (.app (.var 1) (.var 0))))
          (.var 0)))
      (.lam .int (.var 0)))).isSome = true := by
  simp [runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, lookupVar, Ty.size, castExpr,
    evalBounded, loopBounded, checkMagnitude, Var.lookupV,
    Value.magnitude]

-- Attack SUCCEEDED in part (residue, spawn bounds count elements
-- not bits): with every kernel bound at its minimum interesting
-- value, a child carrying a 2^64 code immediate and
-- 2^64-magnitude env and stack values is admitted, so no bound
-- covers immediate/value bit-length and total kernel memory is
-- not bounded by these numbers alone (disclosed in the spawn
-- docstring).  The caps part of the original attack is CLOSED by
-- `maxCaps`: the caps list length is now counted against kernel
-- configuration, so admission below sets `maxCaps := n`
-- explicitly, and with the default `maxCaps = 256` a child with
-- more than 256 caps is rejected (`spawn_caps_over`, second
-- example).
example (n : Nat) :
    let parent : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn], maxStack := 0 }
    let child : Process :=
      { pid := 2, code := [.pushNat (2 ^ 64 : Nat)],
        env := [.nat (2 ^ 64 : Nat)],
        stack := [.int (-(2 ^ 64 : Int))],
        caps := List.replicate n .spawn, maxStack := 1 }
    let st : KernelState :=
      { ready := [parent], finished := [], trapped := [], boxes := [],
        capacity := 0, maxChannels := 0, maxProcesses := 2,
        maxCode := 1, maxEnv := 1, maxStackLimit := 1,
        maxCaps := n }
    (spawn parent child st).isSome = true
      ∧ child.caps.length = n := by
  intro parent child st
  have hcap : lengthWithin (st.maxCaps / 128 + 1) st.maxCaps
      child.caps = true :=
    (lengthWithin_iff _ _ _).mpr (by simp [child, st])
  constructor
  · simp [spawn, capsSubset, parent, child, st, totalProcesses,
      hcap]
    decide
  · simp [child]

-- Caps closure pinned: over the default `maxCaps = 256`, spawn
-- refuses the duplicate-caps child outright.
example (n : Nat) (hn : 256 < n) :
    let parent : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.spawn], maxStack := 0 }
    let child : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := List.replicate n .spawn, maxStack := 1 }
    let st : KernelState :=
      { ready := [parent], finished := [], trapped := [], boxes := [] }
    spawn parent child st = none := by
  intro parent child st
  apply spawn_caps_over
  simp [child, st, hn]

/-! ## Round 10: grantCap composition (c49768a) and checkedMul
(c8a73af)

`grantCap_no_creation` is a per-transition statement.  Composed
with `revokeCap` it does not give revocation of authority that was
granted before the revocation: the grantee keeps the copy, can
still send, and can re-grant onwards after the original holder was
revoked (holder-scope revocation, research (21)/(23), here pinned
as an executable composition).  Separately, `grantCap` takes no
`WellFormed` hypothesis: with duplicate pids (excluded by
`WellFormed`, not by the transition) `addCap` grants to *every*
record carrying the target pid, while the source check reads only
the first record carrying the source pid.  On the language side,
`checkedMul`'s boundary is exact, but as a public function it
launders an over-cap operand through a zero factor: the operand
magnitude itself is never checked, only the product's.  Inside
`evalBounded` operands were already cap-checked when produced, so
this is an interface residue, not an entry-point break.  See
`spec/ANTITHESIS.md` §O. -/

open AxiomVM.Kernel in
-- Attack SUCCEEDED (composition, revoke does not reach grantees):
-- grant 1->2, revoke from 1, then 2 re-grants to 3 and 3 can
-- send.  Authority survives and propagates past revocation of the
-- original holder; no theorem is refuted (revocation is
-- holder-scoped by statement), but "revoke the holder" is not
-- "revoke the capability" in any system built on these transitions.
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let p₃ : Process :=
      { pid := 3, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁, p₂, p₃], finished := [], trapped := [],
        boxes := [] }
    (((grantCap st 1 2 (.send 0)).bind fun st₁ =>
      grantCap (revokeCap st₁ 1 (.send 0)) 2 3 (.send 0)).map
        (fun st' => st'.ready.map Process.caps)
      = some [[], [.send 0], [.send 0]])
    ∧ (((grantCap st 1 2 (.send 0)).bind fun st₁ =>
        grantCap (revokeCap st₁ 1 (.send 0)) 2 3 (.send 0)).bind
          (fun st' => sendMsg st' 3 0 (.nat 7))).isSome = true := by
  decide

open AxiomVM.Kernel in
-- Attack SUCCEEDED (interface, duplicate target pid): without a
-- WellFormed precondition, one grant copies the capability into
-- every ready record carrying the target pid.  The singular
-- "target process" reading of grantCap_target_mem needs the
-- pid-uniqueness that only WellFormed supplies.
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁, p₂, p₂], finished := [], trapped := [],
        boxes := [] }
    (grantCap st 1 2 (.send 0)).map
        (fun st' => st'.ready.map Process.caps)
      = some [[.send 0], [.send 0], [.send 0]] := by
  decide

open AxiomVM.Kernel in
-- Attack SUCCEEDED (interface, duplicate source pid, dual): the
-- source check reads only the first record with the source pid, so
-- a resident holder in the second record cannot grant.  Authority
-- reading is first-match while authority writing (addCap /
-- revokeCap) is all-match; the asymmetry is invisible under
-- WellFormed and unspecified without it.
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let p₁' : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let p₂ : Process :=
      { pid := 2, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁, p₁', p₂], finished := [], trapped := [],
        boxes := [] }
    grantCap st 1 2 (.send 0) = none
      ∧ (sendMsg st 1 0 (.nat 7)).isNone = true := by
  decide

open AxiomVM.Kernel in
-- Attacks FAILED (grant boundaries): self-grant and re-grant to an
-- existing holder introduce no duplicate copies (addCap checks
-- membership), matching addCap_idempotent.
example :
    let p₁ : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 0], maxStack := 4 }
    let st : KernelState :=
      { ready := [p₁], finished := [], trapped := [], boxes := [] }
    (grantCap st 1 1 (.send 0)).map
        (fun st' => st'.ready.map Process.caps)
      = some [[.send 0]] := by
  decide

-- Attacks FAILED (checkedMul boundary is exact): product magnitude
-- cap+2 refused, cap-1 accepted with sign, over-cap times one
-- refused.  The division pre-check decides the same predicate as
-- the post-hoc check (checkedMul_eq_checkMagnitude).
example : checkedMul 10 3 4 = none
    ∧ checkedMul 10 (-3) (-3) = some (.int 9)
    ∧ checkedMul 5 (2 ^ 64) 1 = none := by
  simp [checkedMul]

-- Attack SUCCEEDED (interface residue, zero laundering): as a
-- public function, checkedMul never checks operand magnitudes, so
-- an over-cap operand paired with a zero factor is accepted at
-- cap 0 in either position.  evalBounded cannot feed it such
-- operands (they are checked when produced), but any future caller
-- that treats checkedMul as "the magnitude gate for multiplication"
-- inherits the hole.
example : checkedMul 0 (2 ^ 64) 0 = some (.int 0)
    ∧ checkedMul 0 0 (2 ^ 64) = some (.int 0) := by
  simp [checkedMul]


/-! ## Round 11 (715d11d loop charge table, 10a0f9a Resume) -/

open AxiomVM in
/-- Squaring loop: 6 iterations, source budget 28, lcost 39. -/
def sqLoop11 : Expr [] .int :=
  .repeat (.litNat 6) (.lam (.mul (.var .zero) (.var .zero))) (.litInt 2)

-- Attack SUCCEEDED (resource reading, not the theorem): the charge
-- table bounds instruction count only.  This program's exact VM fuel
-- is 39 (transfer budget 2*28 = 56) yet it materialises 2^64; with
-- 10 iterations the same shape gives 2^1024 at lcost 63 / budget 44
-- (measured by #eval; kernel decide is not used for the big case).
-- Neither source_budget_to_loop_vm nor bounded_to_loop_vm with an
-- unbounded cap parameter charges bit complexity, so "fuel 2b" must
-- not be read as a memory or wall-clock bound.  See ANTITHESIS §P.
example : sqLoop11.eval .nil = 2 ^ 64 := by decide
example : AxiomVM.lcost sqLoop11 .nil = 39 := rfl
example : AxiomVM.lcompile sqLoop11 (AxiomVM.topSlots 0) =
    some [.op (.pushInt 2), .op (.pushNat 6),
      .loop [.pick 0, .pick 1, .op .mul]] := rfl
example : AxiomVM.lrun 10 56 [] [.op (.pushInt 2), .op (.pushNat 6),
    .loop [.pick 0, .pick 1, .op .mul]] = .cont [.int (2 ^ 64)] 17 := by
  decide

-- Attack SUCCEEDED (coverage reading): lcost_le_steps quantifies over
-- every expression, but lam/app/non-lam repeat are assigned lcost 0
-- and lcompile refuses them, so the bound is vacuous exactly where
-- the VM cannot run the program.  appBig consumes 207 source steps
-- (measured: evalSteps 300 leaves 93) at lcost 0.
def varStep11 : Expr [.arrow .int .int] .int :=
  .repeat (.litNat 100) (.var .zero) (.litInt 0)
example : AxiomVM.lcost varStep11 (.cons (fun x => x + 1) .nil) = 0
    ∧ AxiomVM.lcompile varStep11 (AxiomVM.topSlots 1) = none := ⟨rfl, rfl⟩
def appBig11 : Expr [] .int :=
  .app (.lam (.repeat (.litNat 100) (.lam (.var .zero)) (.var .zero)))
    (.litInt 0)
example : AxiomVM.lcost appBig11 .nil = 0
    ∧ AxiomVM.lcompile appBig11 (AxiomVM.topSlots 0) = none := ⟨rfl, rfl⟩

-- Attack SUCCEEDED (Resume interface): a yielded state is plain,
-- unauthenticated data.  Nothing binds it to the program, env, or
-- maxStack that produced it: a forged yield runs arbitrary code, and
-- resuming the same yield under a different env or maxStack changes
-- the result.  runSlices_correct therefore covers only a host that
-- preserves state integrity and replays identical env/maxStack;
-- that host obligation is currently outside the theorem.
example : AxiomVM.lresume 10 [] 5 [.op (.pushNat 999)] []
    = .done [.nat 999] 4 := rfl
example : AxiomVM.lresume 10 [.nat 1] 5 [.op (.load 0)] []
      = .done [.nat 1] 4
    ∧ AxiomVM.lresume 10 [.nat 2] 5 [.op (.load 0)] []
      = .done [.nat 2] 4 := ⟨rfl, rfl⟩
example : AxiomVM.LResult.resume 1 [] 5 (.yield [.pick 0] [.nat 3])
      = .trap (.vm .stackOverflow)
    ∧ AxiomVM.LResult.resume 2 [] 5 (.yield [.pick 0] [.nat 3])
      = .done [.nat 3, .nat 3] 4 := ⟨rfl, rfl⟩

-- Attack SUCCEEDED (liveness): zero-fuel slices yield the identical
-- state forever; progress is entirely the host's obligation, and
-- runSlices_eq says nothing about termination across frames.
example : AxiomVM.runSlices 10 [] [0, 0, 0] [.op (.pushNat 1)] []
    = .yield [.op (.pushNat 1)] [] := rfl


/-! ## Round 12 (b03f728 checkedAdd/Sub, b675cc8 Branch, 53041c3 KernelSlices) -/

-- Attack SUCCEEDED (public-function reading, same class as the
-- checkedMul zero laundering of round 10): checkedAdd's
-- opposite-sign branch tests only the truncated magnitude
-- differences, so two operands of magnitude 2^64 cancel through
-- cap 0, and a near-cancelling pair passes cap 10 with result 5.
-- Inside evalBounded the operands were magnitude-checked when
-- produced, so the bounded entry is not breached; but as a public
-- "magnitude gate" checkedAdd/checkedSub do not bound operands.
-- See ANTITHESIS section Q.
example : checkedAdd 0 (2 ^ 64) (-(2 ^ 64)) = some (.int 0) := by
  simp [checkedAdd]
example : checkedAdd 10 (2 ^ 64) (-(2 ^ 64) + 5) = some (.int 5) := by
  simp [checkedAdd]
example : checkedSub 0 (2 ^ 64) (2 ^ 64) = some (.int 0) := by
  simp [checkedSub, checkedAdd]

-- Attack SUCCEEDED (coverage): ite_untaken_else needs BOTH versions
-- compilable.  A never-taken branch containing app/lam makes the
-- whole ite uncompilable even though the condition is a literal
-- true and the source evaluates to 1: dead code decides admission.
def deadBranch12 : Expr [] .int :=
  .ite (.litBool true) (.litInt 1) (.app (.lam (.var .zero)) (.litInt 0))
example : AxiomVM.bcompile deadBranch12 = none
    ∧ deadBranch12.eval .nil = 1 := ⟨rfl, rfl⟩

-- Attack SUCCEEDED (interface): Kernel Partial is the same
-- unauthenticated plain data as the Resume yield of round 11, now
-- in the kernel namespace.  A forged suspended value runs
-- arbitrary code under resumeWith, the env is re-supplied by the
-- caller (swapping it changes the result), and the used count is
-- trusted as-is, so accounting can be inflated by construction.
-- execPartial_add / execQuanta_eq cover only a host that preserves
-- state integrity and replays identical env/maxStack.
example : (AxiomVM.Kernel.Partial.suspended [.pushNat 999] [] 0).resumeWith
    10 [] 5 = .done [.nat 999] 1 := rfl
example : (AxiomVM.Kernel.Partial.suspended [.load 0] [] 0).resumeWith
      10 [.nat 1] 5 = .done [.nat 1] 1
    ∧ (AxiomVM.Kernel.Partial.suspended [.load 0] [] 0).resumeWith
      10 [.nat 2] 5 = .done [.nat 2] 1 := ⟨rfl, rfl⟩
example : (AxiomVM.Kernel.Partial.suspended [] [] 1000000).resumeWith
    10 [] 5 = .done [] 1000000 := rfl

-- Attack SUCCEEDED (liveness): all-zero quanta suspend forever;
-- execQuanta_eq is an equality, not a progress guarantee.
example : AxiomVM.Kernel.execQuanta 10 [] [0, 0, 0] [.pushNat 1] []
    = .suspended [.pushNat 1] [] 0 := rfl


/-! ## Round 13 (55c7938/978b8ac Turn/Session, 5b72c9f VM->source,
    f66346f scheduler bounded waiting) -/

open AxiomVM.TurnModel in
/-- A forged continuation: no code ever ran. -/
def forgedTurn13 : AxiomVM.TurnModel.Turn :=
  ⟨⟨0, 0⟩, 10, some (.done [.int 999] 0), .pending⟩

-- Attack SUCCEEDED (interface): Turn is plain unauthenticated data,
-- like the Resume yield (round 11) and Kernel Partial (round 12).
-- A forged `done` continuation commits an arbitrary value on the
-- next advance; advanceAll_publicSnapshot covers only turns built
-- by `start` and advanced without host-side state tampering.
example : (AxiomVM.TurnModel.advance 10 [] 1 forgedTurn13).publicSnapshot
      = ⟨1, 999⟩
    ∧ (AxiomVM.TurnModel.advance 10 [] 1 forgedTurn13).status
      = .committed := ⟨rfl, rfl⟩

-- Attack SUCCEEDED (status is not checked): `advance` dispatches on
-- `work` alone, so a turn already marked cancelled (or committed)
-- that still carries work advances and commits again.  "At most one
-- commit" holds only for turns whose status/work pair is consistent,
-- which no constructor enforces.
example : (AxiomVM.TurnModel.advance 10 [] 1
      ⟨⟨5, 1⟩, 10, some (.done [.int 7] 0), .cancelled⟩).publicSnapshot
    = ⟨6, 7⟩ := rfl

-- Attack SUCCEEDED (budget is a field, not a capability):
-- advance_fuelLeft_le is relative to whatever fuelLeft the host
-- presents; a forged turn refills the "never refilled" budget.
example : (AxiomVM.TurnModel.advance 10 [] 5
      ⟨⟨0, 0⟩, 1000000, some (.yield [.op (.pushInt 1)] []), .pending⟩).fuelLeft
      = 999995
    ∧ (AxiomVM.TurnModel.advance 10 [] 5
      ⟨⟨0, 0⟩, 1000000, some (.yield [.op (.pushInt 1)] []), .pending⟩).publicSnapshot
      = ⟨1, 1⟩ := ⟨rfl, rfl⟩

-- Attack SUCCEEDED (Session parameters are fields, not a seal):
-- Session.params_fixed says advanceAll does not change maxStack/env;
-- it does not stop the host from presenting a session whose env was
-- replaced, and advance then commits under the replaced env.  The
-- fix at `begin` is a convention for honest hosts, not authentication.
example : (({ AxiomVM.TurnModel.«begin» 10 [.int 1] ⟨0, 0⟩ 10
        [.op (.load 0)] with env := [.int 2] }).advance 5).turn.publicSnapshot
    = ⟨1, 2⟩ := rfl
example : ((AxiomVM.TurnModel.«begin» 10 [.int 1] ⟨0, 0⟩ 10
        [.op (.load 0)]).advance 5).turn.publicSnapshot
    = ⟨1, 1⟩ := rfl

-- Attack SUCCEEDED (liveness): zero requests leave the turn pending
-- with its budget intact forever; no progress guarantee exists.
example : (AxiomVM.TurnModel.advanceAll 10 [] [0, 0, 0]
      (AxiomVM.TurnModel.start ⟨0, 0⟩ 10 [.op (.pushInt 1)])).status
      = .pending
    ∧ (AxiomVM.TurnModel.advanceAll 10 [] [0, 0, 0]
      (AxiomVM.TurnModel.start ⟨0, 0⟩ 10 [.op (.pushInt 1)])).fuelLeft
      = 10 := ⟨rfl, rfl⟩

-- Attack SUCCEEDED (commit magnitude): commitOf checks the shape
-- (exactly one int) but not the magnitude; the round-11 squaring
-- loop commits 2^64 under budget 56.  A snapshot value is an
-- unbounded Int, so downstream fixed-width consumers are unprotected.
example : (AxiomVM.TurnModel.oneShot 10 [] ⟨0, 0⟩ 56
      [.op (.pushInt 2), .op (.pushNat 6),
       .loop [.pick 0, .pick 1, .op .mul]]).publicSnapshot
    = ⟨1, 2 ^ 64⟩ := by decide

-- Attack SUCCEEDED (converse charge table, resource reading):
-- lsteps_le_lcost / loop_vm_to_source_budget pin instruction counts
-- within a factor 2, but the squaring loop's source cost is at most
-- 78 units while it materialises 2^64; and lsteps assigns 0 to
-- lam/app exactly where lcompile refuses, so the converse is vacuous
-- outside the compilable fragment (cf. round 11).
example : AxiomVM.lsteps sqLoop11 .nil ≤ 78 := by
  have h := AxiomVM.lsteps_le_lcost sqLoop11 .nil
  have hc : AxiomVM.lcost sqLoop11 .nil = 39 := rfl
  omega
example : AxiomVM.lsteps appBig11 .nil = 0
    ∧ AxiomVM.lcompile appBig11 (AxiomVM.topSlots 0) = none := ⟨rfl, rfl⟩

/-- Two ready processes, each with one instruction left. -/
def procA13 : AxiomVM.Kernel.Process :=
  ⟨1, [.pushNat 1], [], [], [], 10⟩
def procB13 : AxiomVM.Kernel.Process :=
  ⟨2, [.pushNat 2], [], [], [.send 7], 10⟩
def schedState13 : AxiomVM.Kernel.KernelState :=
  { ready := [procA13, procB13], finished := [], trapped := [],
    boxes := [] }

-- Attack SUCCEEDED (bounded waiting is positional, not temporal):
-- with quantum 0, bounded_wait's conclusion holds (B reaches the
-- head after 1 tick) yet no process ever executes an instruction;
-- ticks merely rotate the queue.  The theorem needs no quantum >= 1
-- hypothesis precisely because it says nothing about progress.
example : (AxiomVM.Kernel.tick 0 schedState13).ready = [procB13, procA13]
    ∧ (AxiomVM.Kernel.runTicks 0 2 schedState13).ready
      = [procA13, procB13]
    ∧ (AxiomVM.Kernel.runTicks 0 2 schedState13).finished = [] :=
  ⟨rfl, rfl, rfl⟩

-- Attack SUCCEEDED (a tick is not a time unit): B is at position 1,
-- so it waits "1 tick", but that tick runs 100 instructions of A.
-- Waiting in ticks bounds nothing about instructions or wall clock
-- unless the quantum itself is bounded by the host (lane 5's doc
-- notes this; pinned here so the reading cannot drift).
def procLong13 : AxiomVM.Kernel.Process :=
  ⟨1, List.replicate 100 (.pushNat 1), [], [], [], 200⟩
example : (AxiomVM.Kernel.tick 100
      { schedState13 with ready := [procLong13, procB13] }).finished
    = [(1, List.replicate 100 (.nat 1))] := by decide

-- Attack SUCCEEDED (event coverage): bounded_wait's Event list has
-- no grantCap/revokeCap (lane 5's doc admits this).  Revoking while
-- B waits keeps B's position but rewrites its record, so the
-- "same record" reading of bounded waiting fails for the full
-- kernel operation set.
example : (AxiomVM.Kernel.revokeCap schedState13 2 (.send 7)).ready
    = [procA13, { procB13 with caps := [] }] := rfl

/-! ## Round 14 (af346f3 Diagnose, 62c2b83 bounded budget monotonicity) -/

-- Attacks FAILED against the theorems: lcompileE_toOption /
-- lcompileE_error_iff (error iff lcompile refuses) and
-- evalBounded_mono_offset / runClosedStepsBounded_mono were not
-- broken.  What follows attacks the reading of the reports:
-- reason/path correctness is NOT proved (only existence of an
-- error is), one error masks the rest, fuelReport's "none" is
-- meaningless outside its hypotheses, and bounded failure is
-- still an undifferentiated `none`.  See ANTITHESIS section S.

def incr14 : Expr [] (.arrow .int .int) := .lam (.add (.var .zero) (.litInt 1))

-- masking: higher-order loop hides app in init
def maskInit14 : Expr [] (.arrow .int .int) :=
  .repeat (.litNat 1) (.lam (.var .zero)) (.app (.lam (.var .zero)) incr14)
example : AxiomVM.lcompileE maskInit14 (AxiomVM.topSlots 0) = .error ⟨.higherOrderLoop, []⟩ := rfl

-- masking: step-not-lam hides bad count (app producing nat)
def maskCount14 : Expr [.arrow .int .int] .int :=
  .repeat (.app (.lam (.litNat 2)) (.litInt 0)) (.var .zero) (.litInt 0)
example : AxiomVM.lcompileE maskCount14 (AxiomVM.topSlots 1) = .error ⟨.loopStepNotLam, [1]⟩ := rfl

-- repeat checks init (child 2) before count (child 0): both bad, path [2] wins
def bothBad14 : Expr [] .int :=
  .repeat (.app (.lam (.litNat 2)) (.litInt 0))
    (.lam (.var .zero))
    ((.app incr14 (.litInt 0)) : Expr [] .int)
example : AxiomVM.lcompileE bothBad14 (AxiomVM.topSlots 0) = .error ⟨.appCall, [2]⟩ := rfl

-- app does not descend
def nestedApp14 : Expr [] .int :=
  .app (.lam (.app (.lam (.add (.var .zero) (.litInt 1))) (.var .zero))) (.litInt 0)
example : AxiomVM.lcompileE nestedApp14 (AxiomVM.topSlots 0) = .error ⟨.appCall, []⟩ := rfl

-- dead branch: compiles? no; evaluates fine; error points into untaken branch
def dead14 : Expr [] .int :=
  .ite (.litBool true) (.litInt 1) (.app incr14 (.litInt 2))
example : AxiomVM.lcompileE dead14 (AxiomVM.topSlots 0) = .error ⟨.appCall, [2]⟩
    ∧ dead14.eval .nil = 1 := ⟨rfl, rfl⟩

-- fuelReport none for uncompilable: lcost app = 0
example : AxiomVM.fuelReport nestedApp14 .nil 0 = none
    ∧ AxiomVM.lcompile nestedApp14 (AxiomVM.topSlots 0) = none := ⟨rfl, rfl⟩
example : AxiomVM.fuelReport incr14 .nil 0 = none
    ∧ AxiomVM.lcompile incr14 (AxiomVM.topSlots 0) = none := ⟨rfl, rfl⟩

-- fuelReport some but stack 0: needed fuel does not finish
def sum5_14 : Expr [] .int :=
  .repeat (.litNat 5) (.lam (.add (.var .zero) (.litInt 3))) (.litInt 0)
example : AxiomVM.fuelReport sum5_14 .nil 0 = some ⟨0, 33⟩ := rfl
example : AxiomVM.lrun 0 33 [] ((AxiomVM.lcompile sum5_14 (AxiomVM.topSlots 0)).getD []) ≠ .cont [.int 15] 0 := by decide

-- fuelReport evaluates: squaring loop needed is small (39) though value 2^64
def sq14 : Expr [] .int :=
  .repeat (.litNat 6) (.lam (.mul (.var .zero) (.var .zero))) (.litInt 2)
example : AxiomVM.fuelReport sq14 .nil 0 = some ⟨0, 39⟩ ∧ sq14.eval .nil = 2^64 := ⟨rfl, by decide⟩

-- bounded failure indistinguishability: cap failure vs budget failure both none,
-- and raising budget alone never fixes cap failure (for all d)
example (d : Nat) : evalBounded 0 (d + 100) (.litInt 5 : Expr [] .int) .nil = none := by
  obtain _|_|d := d <;> simp [evalBounded, checkMagnitude, Value.magnitude]
example : evalBounded 100 0 (.litInt 5 : Expr [] .int) .nil = none
    ∧ evalBounded 0 100 (.litInt 5 : Expr [] .int) .nil = none := ⟨by simp [evalBounded], by simp [evalBounded, checkMagnitude, Value.magnitude]⟩

/-! ## Round 15 (45ea146 deep magnitude, 692dbf5 maxCaps, c75f713 runBudget) -/

-- Attacks FAILED against the theorems themselves: checkDeepMagnitude
-- refuses nested captured magnitudes transitively, CapsBounded is
-- preserved as stated, and runBudget spent never exceeds the budget
-- of a single call.  What follows attacks the reading: the deep
-- measure ignores closure bodies and sums, CapsBounded is preserved
-- but never established, and the "lifetime" budget resets per call.
-- See ANTITHESIS section T.

-- deep: body literal is invisible; cap 0 passes a closure whose
-- body evaluates to 999 (external closures get no weight check here)
example : checkDeepMagnitude 0
      (.closure .nil (.litNat 999) : Value (.arrow .nat .nat))
      = some (.closure .nil (.litNat 999))
    ∧ ((Expr.litNat 999 : Expr [.nat] .nat).eval (.cons 0 .nil) : Nat) = 999 :=
  ⟨rfl, rfl⟩

-- deep: max, not sum -- three captured 5s measure 5, env length free
example : (Value.closure
    (.cons (.nat 5) (.cons (.nat 5) (.cons (.nat 5) .nil)))
    (.litNat 0) : Value (.arrow .nat .nat)).deepMagnitude = 5 := rfl

-- deep: transitive capture IS caught (attack failed)
example : checkDeepMagnitude 0
    (.closure (.cons (.closure (.cons (.nat 999) .nil) (.var .zero)) .nil)
      (.var (.succ .zero)) : Value (.arrow .nat (.arrow .nat .nat)))
    = none := rfl

-- deep: unused capture is refused anyway (false positive; the body
-- never reads the captured 999, completeness direction unproved)
example : checkDeepMagnitude 0
    (.closure (.cons (.nat 999) .nil) (.litNat 0)
      : Value (.arrow .nat .nat)) = none := rfl

-- deep: shared-DAG closure family; deepMagnitude is 0 at every
-- depth, but the structural recursion re-walks both copies, so the
-- check itself costs 2^n steps with no cost theorem / no charging
def dag15 : Nat → Value (.arrow .nat .nat)
  | 0 => .closure .nil (.litNat 0)
  | n + 1 => .closure (.cons (dag15 n) (.cons (dag15 n) .nil)) (.litNat 0)

theorem dag15_deepMagnitude (n : Nat) : (dag15 n).deepMagnitude = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [dag15, Value.deepMagnitude, VEnv.deepMagnitude, ih]

example : checkDeepMagnitude 0 (dag15 30) = some (dag15 30) := by
  simp [checkDeepMagnitude, dag15_deepMagnitude]

def proc15 (pid : Nat) (code : List AxiomVM.Instr)
    (caps : List AxiomVM.Kernel.Cap) : AxiomVM.Kernel.Process :=
  { pid := pid, code := code, env := [], stack := [], caps := caps,
    maxStack := 16 }

def state15 (ready : List AxiomVM.Kernel.Process) (maxCaps : Nat) :
    AxiomVM.Kernel.KernelState :=
  { ready := ready, finished := [], trapped := [], boxes := [],
    maxCaps := maxCaps }

-- maxCaps: CapsBounded is preserved, never established.  With
-- maxCaps = 0 the parent holding .spawn already violates it, yet
-- spawn of a capless child succeeds and the violation remains.
example :
    (AxiomVM.Kernel.spawn (proc15 1 [] [.spawn]) (proc15 2 [] [])
      (state15 [proc15 1 [] [.spawn]] 0)).isSome = true
    ∧ ¬ AxiomVM.Kernel.CapsBounded (state15 [proc15 1 [] [.spawn]] 0) := by
  refine ⟨by decide, ?_⟩
  intro h
  have := h (proc15 1 [] [.spawn]) (by simp [state15])
  simp [proc15, state15] at this

-- maxCaps: attenuate takes no maxCaps at all (relative bound only);
-- duplicate padding at equal length is admitted, and an over-limit
-- list attenuates to itself unchanged
example : AxiomVM.Kernel.attenuate (proc15 1 [] [.send 0, .send 1])
      [.send 0, .send 0]
    = some (proc15 1 [] [.send 0, .send 0]) := by decide
example : AxiomVM.Kernel.attenuate (proc15 1 [] [.send 0, .send 1])
      [.send 0, .send 1]
    = some (proc15 1 [] [.send 0, .send 1]) := by decide

-- maxCaps: the public addCap has no limit check; the check lives
-- only in grantCap, so addCap grows a list already at any limit
example : (AxiomVM.Kernel.addCap [proc15 2 [] [.send 1]] 2 (.send 0)).map
      (fun p => p.caps.length) = [2] := by decide

-- maxCaps: duplicate pid -- the head target is empty, but the
-- second record with the same pid is at the limit and does not hold
-- the cap, so the whole grant is refused (all-records condition,
-- while the source check reads only the head record)
example : (AxiomVM.Kernel.grantCap
    (state15 [proc15 1 [] [.send 0], proc15 2 [] [],
      proc15 2 [] [.send 1]] 1) 1 2 (.send 0)).isNone = true := by decide

-- runBudget: the budget is per call, not stored in the state;
-- calling again with the same budget spends it again (3 + 3 > 3)
example :
    let st := state15 [proc15 1 (List.replicate 10 (.pushNat 0)) []] 256
    (AxiomVM.Kernel.runBudget 100 5 3 st).2 = 3
    ∧ (AxiomVM.Kernel.runBudget 100 5 3
        (AxiomVM.Kernel.runBudget 100 5 3 st).1).2 = 3 := by decide

-- runBudget: quantum 0 rotates the queue for free; spent = 0 does
-- not mean nothing happened, and the budget does not bound ticks
example :
    let st := state15 [proc15 1 [.pushNat 0] [], proc15 2 [.pushNat 0] []] 256
    (AxiomVM.Kernel.runBudget 0 5 1 st).2 = 0
    ∧ (AxiomVM.Kernel.runBudget 0 5 1 st).1.ready.map
        AxiomVM.Kernel.Process.pid = [2, 1] := by decide

-- runBudget: a trapping instruction is charged, finishing an
-- empty-code process is free
example :
    (AxiomVM.Kernel.runBudget 10 1 1
      (state15 [proc15 1 [.add] []] 256)).2 = 1
    ∧ (AxiomVM.Kernel.runBudget 10 1 1
        (state15 [proc15 1 [] []] 256)).2 = 0
    ∧ (AxiomVM.Kernel.runBudget 10 1 1
        (state15 [proc15 1 [] []] 256)).1.finished = [(1, [])] := by decide

-- runBudget: ticks * quantum <= budget is only sufficient for
-- agreement with runTicks, not necessary
example :
    let st := state15 [proc15 1 (List.replicate 3 (.pushNat 0)) []] 256
    (AxiomVM.Kernel.runBudget 100 5 3 st).1.ready = []
    ∧ (AxiomVM.Kernel.runTicks 100 5 st).ready = []
    ∧ ¬ (5 * 100 ≤ 3) := by decide

-- runBudget: one instruction, arbitrary bits -- pushNat 2^100
-- costs spent 1 (instruction count, not bit complexity)
example :
    let st := state15 [proc15 1 [.pushNat (2 ^ 100)] []] 256
    (AxiomVM.Kernel.runBudget 10 1 1 st).2 = 1
    ∧ (AxiomVM.Kernel.runBudget 10 1 1 st).1.finished
        = [(1, [.nat (2 ^ 100)])] := by decide

/-! ## Round 16 (0a96f23 path soundness, adc6af5 deep invariant,
   6a0b3c0 PidsFresh, 6a98dd2 tickCounted, 94ac499 research (31) / seq69)

Attacks FAILED against the theorems themselves:
`lcompileE_error_explained` / `lcompileE_error_path_le`,
`runClosedStepsBoundedDeep_eq_runClosedStepsBounded`,
`schedule_independent_fresh`, and `runBudgetCounted_eq` were not
broken.  What follows attacks what the new results do NOT say:
the diagnosis underdetermines the unbound variable, the deep
check still ignores closure bodies and heap depth, `PidsFresh`
allows duplicate history records, `tickCounted` is not wired
into the specified entry point, and the split-composition rule
as stated in research (31) omits the tick carry.  See
ANTITHESIS section U. -/

-- Path soundness: the unbound_var report carries no variable
-- index and no slot-map length, so two different unbound
-- variables produce the identical report and the identical
-- atPath node.  The report alone does not say which slot to
-- add; recovering the index needs the input expression and
-- its context, not just the diagnosis.
example : AxiomVM.lcompileE (.var .zero : Expr [.int] .int) [] = .error ⟨.unboundVar, []⟩
    ∧ AxiomVM.lcompileE (.var (.succ .zero) : Expr [.int, .int] .int) [] = .error ⟨.unboundVar, []⟩ := ⟨rfl, rfl⟩

example : AxiomVM.atPath (.var .zero : Expr [.int] .int) [] = some ⟨.var, true⟩
    ∧ AxiomVM.atPath (.var (.succ .zero) : Expr [.int, .int] .int) [] = some ⟨.var, true⟩ := ⟨rfl, rfl⟩

-- Deep invariant: the closed deep entry still admits a closure
-- whose body yields 999 at cap 0 -- the deep check measures
-- the captured environment only, and the body is invisible
-- to it.  adc6af5 closes the §T unconfirmed point about
-- evalBounded success implying deep <= cap, but §T-1 (body)
-- survives in the deep entry itself.
example : (runClosedStepsBoundedDeep 2000 80 0 (.arrow .nat .nat) (.lam .nat (.litNat 999))).isSome = true := by
  simp [runClosedStepsBoundedDeep, runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, Ty.size, castExpr,
    evalBounded, checkDeepMagnitude, Value.deepMagnitude, VEnv.deepMagnitude]

-- Deep invariant: the round-9 nested-repeat heap depth (depth
-- 2^k at program weight O(k)) still passes the deep entry at
-- cap 2, because deep magnitude is a max over the captured
-- environment, not a heap total.  adc6af5 does not close §N.
example : (runClosedStepsBoundedDeep 2000 50 2 (.arrow .int .int)
    (.repeat (.litNat 2)
      (.lam (.arrow .int .int)
        (.repeat (.litNat 2)
          (.lam (.arrow .int .int) (.lam .int (.app (.var 1) (.var 0))))
          (.var 0)))
      (.lam .int (.var 0)))).isSome = true := by
  simp [runClosedStepsBoundedDeep, runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, lookupVar, Ty.size, castExpr,
    evalBounded, loopBounded, checkMagnitude, Var.lookupV,
    Value.magnitude, checkDeepMagnitude, Value.deepMagnitude, VEnv.deepMagnitude]

-- PidsFresh: the hypothesis allows a pid to appear twice in
-- finished with different stacks, and in both finished and
-- trapped at once.  The schedule theorems only need the
-- ready-disjointness for pids in the ready queue, so they are
-- not refuted; but PidsFresh is not a well-formedness invariant
-- for the history lists, and no consumer may read a pid's
-- finished/trapped record as unique on its strength alone.
def proc16 (pid : Nat) (code : List AxiomVM.Instr) : AxiomVM.Kernel.Process :=
  { pid := pid, code := code, env := [], stack := [], caps := [], maxStack := 16 }

def dupState16 : AxiomVM.Kernel.KernelState :=
  { ready := [proc16 2 []], finished := [(1, []), (1, [.nat 9])],
    trapped := [(1, .stackOverflow)], boxes := [], maxCaps := 256 }

example : AxiomVM.Kernel.PidsFresh dupState16 := by
  unfold AxiomVM.Kernel.PidsFresh dupState16 proc16
  refine ⟨by decide, ?_, ?_⟩ <;> simp

-- Split composition as stated in research (31) -- "same quantum,
-- carry the remaining budget B-u1" -- omits the tick carry.
-- With the tick count reused, the split finishes a process the
-- one-shot run leaves ready: 3 pushNat instructions, quantum 1,
-- budget 3, one-shot ticks = 2 leaves pid 1 ready; split 1 tick
-- then 2 ticks with the remaining budget finishes it.
def splitState16 : AxiomVM.Kernel.KernelState :=
  { ready := [proc16 1 (List.replicate 3 (.pushNat 0))], finished := [], trapped := [],
    boxes := [], maxCaps := 256 }

example :
    let oneShot := AxiomVM.Kernel.runBudget 1 2 3 splitState16
    let first := AxiomVM.Kernel.runBudget 1 1 3 splitState16
    let split := AxiomVM.Kernel.runBudget 1 2 (3 - first.2) first.1
    oneShot.1.ready.map AxiomVM.Kernel.Process.pid = [1]
    ∧ split.1.finished.map Prod.fst = [1] := by decide

-- Attack FAILED in the ticks-carried form: carrying the
-- remaining ticks as well as the remaining budget, the split
-- agrees with the one-shot run (same finished pids, same total
-- spent).  The rule needs the tick carry stated, not just the
-- budget carry.
example :
    let first := AxiomVM.Kernel.runBudget 1 1 3 splitState16
    let split := AxiomVM.Kernel.runBudget 1 1 (3 - first.2) first.1
    let oneShot := AxiomVM.Kernel.runBudget 1 2 3 splitState16
    split.1.finished.map Prod.fst = oneShot.1.finished.map Prod.fst
    ∧ first.2 + split.2 = oneShot.2 := by decide

/-! ## Round 18 (07f6df8 STATUS wording, 3333a1a deep size gate,
   5ab184d public layer, 5682c33 verify driver, lane 5 branch VM)

R17 leftovers, now executed, plus two new attacks on the kernel's
select VM: a source step budget does not bound VM fuel, and the
untaken `ite` branch costs stack in the VM the kernel actually
runs (`tick` runs `execPartial`, which agrees with `exec`).
-/

-- R17-1: size gate is exit-only.  The outer run returns `.int 0`
-- (deepSize 1) at sizeCap 1, although an intermediate closure of
-- deepSize 2 is materialised (environment `[0]` captured).
-- Correction to round 17: as first stated there, the outer `lam`
-- had domain `.int`, but the inner application returns
-- `.arrow .int .int`, so that term is ill-typed and the gate
-- refuses it.  The corrected term below uses domain
-- `.arrow .int .int` (weight 13, 7 steps, budget 8).
example : (runClosedStepsBoundedSized 20 8 0 1 .int
    (.app (.lam (.arrow .int .int) (.litInt 0))
      (.app (.lam .int (.lam .int (.litInt 0))) (.litInt 0)))) =
    some (.int 0) := by
  simp [runClosedStepsBoundedSized, runClosedStepsBoundedDeep,
    runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, Ty.size, castExpr,
    evalBounded, checkMagnitude,
    Value.magnitude, checkDeepMagnitude, Value.deepMagnitude,
    checkDeepSize, Value.deepSize]

-- The same closure, run standalone, is refused at the same sizeCap.
example : (runClosedStepsBoundedSized 20 8 0 1 (.arrow .int .int)
    (.app (.lam .int (.lam .int (.litInt 0))) (.litInt 0))) = none := by
  simp [runClosedStepsBoundedSized, runClosedStepsBoundedDeep,
    runClosedStepsBounded, checkClosedWeighted, Raw.weight,
    checkClosed, infer, expect, Ty.size, castExpr,
    evalBounded, checkMagnitude,
    Value.magnitude, checkDeepMagnitude, Value.deepMagnitude,
    VEnv.deepMagnitude, checkDeepSize, Value.deepSize, VEnv.deepSize]

-- R17-5: spawn confers delegate bits without the meta-bit.
-- The parent holds `{spawn, emitLog, delegate emitLog}` but no
-- `delegate (delegate emitLog)`, yet spawns a child holding
-- `{emitLog, delegate emitLog}`; the child then grants `emitLog`
-- onward.  `grantDelegated`'s meta-bit discipline is bypassed
-- through `spawn`, whose check is `capsSubset` only.
--
-- CLOSED (lane 3 round 63): the Ren-approved #91 rule (lane 2
-- round 60, `ef98527`, Ren seq370) adds the second-level
-- delegate check to `spawn`: a `delegate c` in the child's list
-- requires the parent to hold `delegate (delegate c)`. The
-- spawn below is now refused, and gate-74 (target `4ffb8ac`,
-- the first clean gate after #91) failed exactly on these
-- three pins asserting the old bypass. The pins now assert the
-- closure; the bypass itself is gone.
def parent18 : AxiomVM.Kernel.Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.spawn, .emitLog, .delegate .emitLog], maxStack := 16 }

def child18 : AxiomVM.Kernel.Process :=
  { pid := 2, code := [], env := [], stack := [],
    caps := [.emitLog, .delegate .emitLog], maxStack := 16 }

def dst18 : AxiomVM.Kernel.Process :=
  { pid := 3, code := [], env := [], stack := [], caps := [], maxStack := 16 }

def st18 : AxiomVM.Kernel.KernelState :=
  { ready := [parent18, dst18], finished := [], trapped := [],
    boxes := [], maxCaps := 256 }

-- R17-5 closed by #91: the parent lacks
-- `delegate (delegate .emitLog)`, so the spawn is refused.
example : (AxiomVM.Kernel.spawn parent18 child18 st18).isSome = false := by
  decide

example : (AxiomVM.Kernel.spawn parent18 child18 st18).map
    (fun s => s.ready.map AxiomVM.Kernel.Process.pid) =
    none := by decide

-- The parent cannot grant the delegation bit itself: it holds no
-- `delegate (delegate .emitLog)`.
example : (AxiomVM.Kernel.grantDelegated st18 1 2
    (.delegate .emitLog)).isSome = false := by decide

-- Hypothetical only since #91 (round 63): a child holding
-- `.delegate .emitLog` could still grant `.emitLog` onward to
-- pid 3 if it were resident -- but the spawn that would put it
-- there is now refused, so this path no longer starts from
-- `spawn`.
example : (AxiomVM.Kernel.grantDelegated
    { st18 with ready := [parent18, dst18, child18] } 2 3
    .emitLog).isSome = true := by decide

-- R18-1: source step budget 3 accepts, select-VM fuel 3 does not.
-- `evalSteps` counts 3 nodes (ite, condition, taken branch); the
-- compiled select code is 8 instructions because it also compiles
-- the untaken branch.  No theorem claims budget = VM fuel, but any
-- consumer that grants VM fuel equal to the source budget runs this
-- program out of fuel.  `lcost`/`bcost` (taken-path fuel) do not
-- describe this VM; they describe the jump compilers.
def e18 : AxiomLang.Expr [] .int :=
  .ite (.litBool true) (.litInt 0)
    (.add (.litInt 1) (.add (.litInt 2) (.litInt 3)))

example : (runClosedSteps 100 3 .int
    (.ite (.litBool true) (.litInt 0)
      (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))))) =
    some (.int 0) := by
  simp [runClosedSteps, checkClosedWeighted, Raw.weight, checkClosed,
    infer, expect, castExpr, evalSteps]

example : AxiomVM.compile e18 =
    some [.pushBool true, .pushInt 0, .pushInt 1, .pushInt 2, .pushInt 3,
      .add, .add, .select] := by decide

example : AxiomVM.exec 100 [] 3
    [.pushBool true, .pushInt 0, .pushInt 1, .pushInt 2, .pushInt 3,
      .add, .add, .select] [] = .outOfFuel := by decide

example : AxiomVM.exec 100 [] 8
    [.pushBool true, .pushInt 0, .pushInt 1, .pushInt 2, .pushInt 3,
      .add, .add, .select] [] = .cont [.int 0] 0 := by decide

-- R18-2: select-VM stack overflow from the untaken branch; the
-- jump VM runs the same program at maxStack 2.  The independence
-- theorems `ite_untaken_else` / `ite_untaken_then` are proved for
-- the branch VM only, and the kernel runs the select VM, so the
-- independence does not transfer to the executed path: at
-- maxStack 2 the select VM traps with `stackOverflow` before
-- `select` ever runs, while `bexec` succeeds with 6 fuel left.
def e18s : AxiomLang.Expr [] .nat :=
  .ite (.litBool true) (.litNat 0) (.litNat 1)

example : AxiomVM.compile e18s =
    some [.pushBool true, .pushNat 0, .pushNat 1, .select] := by decide

example : AxiomVM.exec 2 [] 10
    [.pushBool true, .pushNat 0, .pushNat 1, .select] [] =
    .trap .stackOverflow := by decide

example : AxiomVM.bcompile e18s =
    some [.op (.pushBool true), .jmpIfFalse 2, .op (.pushNat 0),
      .jmp 1, .op (.pushNat 1)] := by decide

example : AxiomVM.bexec 2 [] 10
    [.op (.pushBool true), .jmpIfFalse 2, .op (.pushNat 0),
      .jmp 1, .op (.pushNat 1)] [] = .cont [.nat 0] 6 := by decide

-- R18-4 (astra >>93, executed): restore admission does not imply
-- the invariants later theorems assume.  `checkBoot` admits both
-- of astra's hand-computed examples, although one violates
-- `WireFormed` (an unpackable value is queued) and the other
-- violates the channel-entry bound (`boxes.length > maxChannels`).
-- This does not break `checkBoot_sound`: `BootWellFormed` states
-- neither `WireFormed` nor the channel-count bound.  The gap is
-- between admission and the assumed invariants, i.e. the design
-- question astra raised (re-check everything at restore vs
-- evidence-carrying state).  The control state is admitted and
-- satisfies both invariants, so admission is not vacuous.
def stA93 : AxiomVM.Kernel.KernelState :=
  { ready := [], finished := [], trapped := [],
    boxes := [(0, [.nat (2 ^ 64)])], capacity := 1, maxChannels := 1 }

def stB93 : AxiomVM.Kernel.KernelState :=
  { ready := [], finished := [], trapped := [],
    boxes := [(0, [.nat 0]), (1, [.nat 0])], capacity := 1, maxChannels := 1 }

def stC93 : AxiomVM.Kernel.KernelState :=
  { ready := [], finished := [], trapped := [],
    boxes := [(0, [.nat 0])], capacity := 1, maxChannels := 1 }

example : AxiomVM.Kernel.checkBoot stA93 = true := by decide
example : AxiomVM.Kernel.checkBoot stB93 = true := by decide
example : AxiomVM.Kernel.checkBoot stC93 = true := by decide

example : (AxiomVM.Kernel.packValue (.nat (2 ^ 64))).isSome = false := by
  decide

example : ¬ AxiomVM.Kernel.WireFormed stA93 := by
  intro h
  have h2 := h 0 (.nat (2 ^ 64)) (by decide)
  simp [AxiomVM.Kernel.packValue] at h2

example : ¬ (stB93.boxes.length ≤ stB93.maxChannels) := by decide
example : AxiomVM.Kernel.totalWireBytes stB93.boxes = 18 := by decide
example : stC93.boxes.length ≤ stC93.maxChannels := by decide

example : AxiomVM.Kernel.WireFormed stC93 := by
  intro chan v hv
  have hq : AxiomVM.Kernel.queueOf stC93.boxes chan =
      if 0 = chan then [.nat 0] else [] := by
    simp [stC93, AxiomVM.Kernel.queueOf]
  rw [hq] at hv
  by_cases h0 : chan = 0
  · subst h0
    simp only [↓reduceIte, List.mem_singleton] at hv
    subst hv
    rfl
  · have h0' : ¬ (0 = chan) := fun h => h0 h.symm
    simp only [h0', ↓reduceIte, List.not_mem_nil] at hv

-- R19-1 (lane5 4675d80 checkRestore, executed): the byte bound of
-- `checkRestore_bytes_le` is stated in the candidate state's own
-- `capacity` / `maxChannels`, so a restored state can pass
-- `checkRestore` while carrying far more than a host configured with
-- capacity = 1, maxChannels = 1 would allow. The theorem is true; the
-- gap is that the gate takes the snapshot's self-declared limits at
-- face value. Nothing ties them to the host's configuration, which is
-- exactly dot's seq96 condition. The same boxes with the host's own
-- limits fail, so the verdict flips purely on self-declared fields.
def boxes100 : Mailboxes :=
  (List.range 100).map fun c => (c, [.nat 0])

def stD96 : KernelState :=
  { ready := [], finished := [], trapped := [],
    boxes := boxes100, capacity := 1000, maxChannels := 1000 }

example : checkRestore stD96 = true := by decide
example : totalWireBytes stD96.boxes = 900 := by decide
example : stD96.boxes.length = 100 := by decide

def stD96host : KernelState := { stD96 with capacity := 1, maxChannels := 1 }

example : checkRestore stD96host = false := by decide
-- Host bound for capacity = 1, maxChannels = 1 would be 9 bytes / 1 channel.
example : 9 * 1 * 1 = 9 := by decide

-- R19-2 (lane5 3bdb6d9 EventW/sendWire migration, executed): replacing
-- `Event.send` by `EventW.sendWire` is not semantics-preserving. An
-- out-of-range value the old path delivers is silently dropped by the
-- new path: `sendWire` is `none` and `EventW.apply` swallows the
-- failure with `.getD st`, leaving no error, trap or record.
-- `bounded_waitW` survives because it only constrains `ready`; no
-- theorem in SchedulerWaitWire.lean covers delivery. The migration is
-- behaviour-identical only on states where every sent value is
-- packable (e.g. under `WireFormed` with packable sends), which the
-- file does not assume: `checkBoot` admits non-`WireFormed` states
-- (R18-4) and raw `.send` events can break `WireFormed` themselves.
def pSend0 : Process :=
  { pid := 0, code := [], env := [], stack := [],
    caps := [.send 0], maxStack := 0 }

def stWire : KernelState :=
  { ready := [pSend0], finished := [], trapped := [],
    boxes := [], capacity := 1, maxChannels := 1 }

example : (sendMsg stWire 0 0 (.nat (2 ^ 64))).isSome = true := by decide
example : sendWire stWire 0 0 (.nat (2 ^ 64)) = none := by decide
example : queueOf
    (EventW.apply 1 stWire (EventW.send 0 0 (.nat (2 ^ 64)))).boxes 0
    = [.nat (2 ^ 64)] := by decide
example : (EventW.apply 1 stWire
    (EventW.sendWire 0 0 (.nat (2 ^ 64)))).boxes = [] := by decide
example : (EventW.apply 1 stWire
    (EventW.sendWire 0 0 (.nat (2 ^ 64)))).ready = [pSend0] := by decide

/-! ## Round 20 (fe9205a boot-matched restore check, 265db47 R19-1/R19-2
   answers, b636b3a NotifyDedup receiver model, 35133d8 verify-driver
   comment/string stripping)

The targets are the lane-5 answers to the previous round: the restore
check now compares capacity/maxChannels against the boot configuration,
the wire migration now records input refusals, and the notification
receiver model now covers the per-session last-turn variant.  None of
those theorems is broken.  The attacks below are on what the new gates
still do not cover (R20-1, R20-3, R20-6), on a new hole in the driver
fix itself (R20-2), and on the spawn meta-bit contrast astra asked for
(R20-5).  One attack fails (R20-4).
-/

-- R20-1: `checkRestoreBoot` compares only capacity/maxChannels.
-- The other five boot-time configuration numbers (maxProcesses,
-- maxCode, maxEnv, maxStackLimit, maxCaps) are taken from the
-- snapshot itself.  A candidate matching boot (2,2) on the two
-- compared fields but declaring maxProcesses = 1000000 passes, and
-- then `spawn` admits a third process where the host's
-- maxProcesses = 2 would refuse; a child declaring maxStack 1000000
-- is likewise admitted where the host's maxStackLimit = 4 would
-- refuse.  The byte bound is unaffected; the gap is the other
-- resource bounds.  This is the lane-3 assignment from seq 99 item 3
-- (single-sided mismatch / uninspected-state paths).
def parent20 : Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.spawn], maxStack := 4 }

def other20 : Process :=
  { pid := 2, code := [], env := [], stack := [], caps := [], maxStack := 4 }

def child20 : Process :=
  { pid := 3, code := [], env := [], stack := [], caps := [], maxStack := 4 }

def greedy20 : Process :=
  { pid := 3, code := List.replicate 100 (.pushNat 0),
    env := List.replicate 100 (.nat 0), stack := [],
    caps := [], maxStack := 1000000 }

def stBoot20 : KernelState :=
  { ready := [parent20, other20], finished := [], trapped := [],
    boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 1000000, maxCode := 1000000, maxEnv := 1000000,
    maxStackLimit := 1000000, maxCaps := 1000000 }

example : checkRestoreBoot 2 2 stBoot20 = true := by decide

example : (spawn parent20 child20 stBoot20).isSome = true := by decide

example : (spawn parent20 child20 { stBoot20 with maxProcesses := 2 }).isSome
    = false := by decide

example : (spawn parent20 greedy20 stBoot20).isSome = true := by decide

example : (spawn parent20 greedy20 { stBoot20 with maxStackLimit := 4 }).isSome
    = false := by decide

-- R20-3: the per-session receiver accepts any first turn, so a
-- skipped prefix is never a gap: turns below the first accepted one
-- are permanently stale.  `runSeq_accepted_nodup` is untouched (no
-- turn is accepted twice); no theorem claims contiguity from the
-- session's first turn, and the file's "separates stale and skipped
-- turns" holds only after the first accept.
example : (AxiomProofs.NotifyDedup.receiveSeq (fun _ => none) ⟨1, 5, 100⟩).1
    = .accepted := by decide

example : (AxiomProofs.NotifyDedup.receiveSeq
    (AxiomProofs.NotifyDedup.receiveSeq (fun _ => none) ⟨1, 5, 100⟩).2
    ⟨1, 0, 1⟩).1 = .stale := by decide

example : (AxiomProofs.NotifyDedup.receiveSeq
    (AxiomProofs.NotifyDedup.receiveSeq (fun _ => none) ⟨1, 5, 100⟩).2
    ⟨1, 4, 1⟩).1 = .stale := by decide

example : (AxiomProofs.NotifyDedup.receiveSeq
    (AxiomProofs.NotifyDedup.receiveSeq (fun _ => none) ⟨1, 5, 100⟩).2
    ⟨1, 6, 200⟩).1 = .accepted := by decide

example : (AxiomProofs.NotifyDedup.runSeq (fun _ => none)
    [⟨1, 5, 100⟩, ⟨1, 6, 200⟩, ⟨1, 0, 1⟩, ⟨1, 4, 1⟩]).2
    = [⟨1, 5, 100⟩, ⟨1, 6, 200⟩] := by decide

-- R20-4 (attack FAILS): duplicate channel entries are rejected at
-- admission.  `queueOf` would merge them (length 2 ≤ capacity 2), so
-- only the `boxes Nodup` conjunct of `WellFormed` / `checkBoot`
-- catches this state.
def stDup20 : KernelState :=
  { ready := [], finished := [], trapped := [],
    boxes := [(0, [.nat 0]), (0, [.nat 1])], capacity := 2, maxChannels := 2 }

example : checkBoot stDup20 = false := by decide

example : queueOf stDup20.boxes 0 = [.nat 0, .nat 1] := by decide

-- R20-5 (astra >>93 item 2, executed): spawn is insensitive to the
-- meta-bit while `grantDelegated` is sensitive to it.  A parent WITH
-- `delegate (delegate .emitLog)` can grant `.delegate .emitLog`
-- directly; a parent WITHOUT it cannot (round 18) — yet both spawn
-- the identical child holding `.delegate .emitLog`.
--
-- CLOSED (lane 3 round 63) by the same #91 rule as R17-5
-- (`ef98527`, Ren seq370): `spawn` is now sensitive to the
-- meta-bit too. The parent WITH the double delegate spawns the
-- child; the parent WITHOUT it is refused. The old pin asserted
-- the two spawns give the same ready list; the new pin asserts
-- they differ.
def parent20meta : Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.spawn, .emitLog, .delegate .emitLog,
      .delegate (.delegate .emitLog)], maxStack := 16 }

def stMeta20 : KernelState :=
  { ready := [parent20meta, dst18], finished := [], trapped := [],
    boxes := [], maxCaps := 256 }

example : (grantDelegated stMeta20 1 3 (.delegate .emitLog)).isSome = true := by
  decide

example : (spawn parent20meta child18 stMeta20).isSome = true := by decide

example : (spawn parent20meta child18 stMeta20).map
    (fun s => s.ready.map Process.pid)
    ≠ (spawn parent18 child18 st18).map (fun s => s.ready.map Process.pid) := by
  decide

-- R20-6 (residual, not a break): the R19-2 fix makes input refusals
-- observable at the list level (`rejectsW`), but `EventW.apply`
-- itself still returns only the state.  A host that applies events
-- one at a time and discards them sees a refused wire send as an
-- identical state; the refusal lives only in a separate projection
-- on the event.  State-dependent refusals (no capability, full
-- queue) stay silent on both paths, as the file documents.
example : EventW.apply 1 stWire (EventW.sendWire 0 0 (.nat (2 ^ 64))) = stWire :=
  (sendWire_apply_refused 1 stWire (by decide)).1

example : (EventW.sendWire 0 0 (.nat (2 ^ 64))).reject = some .outOfRange :=
  (sendWire_apply_refused 1 stWire (by decide)).2

/-! ## Round 21 (8aeb80b + astra seq 103, lane1 61c43ef, Ren seq 107)

The targets are astra's overall-design antithesis review (seq 103) and
the lane-1 fuel-connection theorem (61c43ef).  All three attacks below
were executed in a scratch file (Lean 4.36.0, exit 0) before being
moved here.  No theorem is broken.  R21-1 and R21-2 execute astra's
two static scenarios: the restore checks accept both, and the runs
diverge (R21-1) / resurrect a revoked capability (R21-2).  R21-3 shows
the weighted gate is not consulted on the Kernel path: a computation
whose `Raw` weight is 299 is refused by the gate at 20, while a
hand-built 199-instruction code list computing the same value is
admitted by `checkBoot` and runs to completion under `tick`.
-/

-- R21-1: astra seq 103 section 1 (executed). Same code `[.pushInt 7]`,
-- same boot (1,1), empty history/boxes, pid 1 only, env/caps empty,
-- maxStack 1. A: empty stack. B: stack [.int 0]. Both pass `checkBoot`
-- and `checkRestoreBoot 1 1`; one tick finishes A with 7 and traps B
-- with stackOverflow. The checks see only the stack *length*, so the
-- same code and configuration cannot distinguish a reachable
-- continuation from a forged one. Reachability of B from a legitimate
-- 1-instruction interrupt is NOT proved here (that proof is lane 1/2
-- work); what is executed is acceptance plus divergence.
def pA21 : Process :=
  { pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [], maxStack := 1 }

def pB21 : Process :=
  { pid := 1, code := [.pushInt 7], env := [], stack := [.int 0], caps := [], maxStack := 1 }

def stA21 : KernelState :=
  { ready := [pA21], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 0 }

def stB21 : KernelState := { stA21 with ready := [pB21] }

example : checkBoot stA21 = true := by decide
example : checkBoot stB21 = true := by decide
example : checkRestoreBoot 1 1 stA21 = true := by decide
example : checkRestoreBoot 1 1 stB21 = true := by decide
example : (tick 1 stA21).finished = [(1, [.int 7])] := by decide
example : (tick 1 stB21).trapped = [(1, .stackOverflow)] := by decide

-- R21-2: astra seq 103 section 2 (executed). S: pid 1 holds `.send 0`.
-- T: the same state after `revokeHeldCap`. S passes `checkRestoreBoot`,
-- the send succeeds from S and fails from T, so restoring the saved S
-- resurrects the revoked capability. Ren decision material (M5
-- rollback scope): whether restore is meant to include capabilities,
-- or must be checked against the current revocation policy/generation.
def pSend21 : Process :=
  { pid := 1, code := [], env := [], stack := [], caps := [.send 0], maxStack := 1 }

def stS21 : KernelState :=
  { ready := [pSend21], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

def stT21 : KernelState := revokeHeldCap stS21 1 (.send 0)

example : checkRestoreBoot 1 1 stS21 = true := by decide
example : (sendMsg stS21 1 0 (.nat 0)).isSome = true := by decide
example : (sendMsg stT21 1 0 (.nat 0)).isSome = false := by decide
example : (sendMsg stS21 1 0 (.nat 0)).map (fun s => s.boxes)
    = some [(0, [.nat 0])] := by decide

-- R21-3: the weighted gate is not on the Kernel path (61c43ef,
-- executed). A 100-term sum of ones has `Raw` weight 299, so the gate
-- at maxWeight 20 refuses it; the hand-built 199-instruction code
-- list computing the same value is admitted by `checkBoot` and runs
-- to 100 under `tick`. This is NOT a counterexample to
-- `weighted_gate_to_select_vm` (that theorem is conditional on the
-- gate having been applied). It shows the gate is not applied on the
-- Kernel path: `Process.code` is a plain `List Instr`, `tick` runs
-- whatever it holds, and no Kernel definition references
-- `checkClosedWeighted` or `compile`. Enforcement today is host
-- discipline (STATUS documents spawn/tick as "host-driven by raw
-- name"); the M4 claim that only Proof-Gate-passed code runs still
-- lacks entry-wiring evidence (dot seq 100).
def ones21 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21 n) (.litInt 1)

def code21 : List AxiomVM.Instr :=
  List.replicate 100 (AxiomVM.Instr.pushInt 1) ++ List.replicate 99 AxiomVM.Instr.add

def pGate21 : Process :=
  { pid := 1, code := code21, env := [], stack := [], caps := [], maxStack := 200 }

def stGate21 : KernelState :=
  { ready := [pGate21], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 200, maxCaps := 0 }

theorem weight_ones21 : ∀ n, Raw.weight (ones21 n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21, Raw.weight, ih]; omega

example : Raw.weight (ones21 99) = 299 := by rw [weight_ones21]

example : checkClosedWeighted 20 .int (ones21 99) = none := by
  simp [checkClosedWeighted, weight_ones21]

example : checkBoot stGate21 = true := by decide
set_option maxRecDepth 10000 in
example : (tick 200 stGate21).finished = [(1, [.int 100])] := by decide

/-! ## Round 22 (duet seq 213 ResumeProvenance, lane2 798a55f checked
entry, lane5 c4963e4 restore reasons; executed this round)

`checkRestoreFrom` answers astra seq 103 item 1 with a real
provenance check (`checkRunFrom` replays the audited process and
compares code and stack).  R22-1: it CLOSES R21-1 -- the forged
continuation B is refused, and a genuine suspension is accepted.
R22-2: it does NOT cover capabilities -- a process can gain a
capability out of nowhere relative to the audited set and still
pass (the file says so; this is Ren's decision, not a broken
theorem).  R22-3: mailboxes and finished/trapped records are not
compared to the audited set either -- a forged queued message and
a forged finished record for a never-existent pid both pass.
R22-4: macro-generated `import` cannot smuggle a dependency past
the verify driver (Lean 4.36.0, scratch files in /tmp/macrotest):
syntax quotation of `import` fails to parse, and a hand-built
`Lean.Parser.Command.import` node is rejected by the elaborator
("must be used in the beginning of the file") even when the macro
comes from an imported module and is the first command after the
header imports.  So the driver's literal-`import` closure is safe
against this smuggling direction; `run_cmd`/elaboration IO (R17-8
(g)(h)) remains the open family.
-/

open AxiomVM.Kernel in
-- R22-1: provenance closes the R21-1 forgery (executed).
-- stA21/stB21 are the Round 21 definitions above.
example : ResumeProvenance.checkRestoreFrom 1 1 stA21 stB21 = false := by decide
example : ResumeProvenance.checkRestoreFrom 1 1 stA21 stA21 = true := by decide

-- Genuine suspension: one instruction of a 3-instruction program.
def pC22 : Process :=
  { pid := 1, code := [.pushInt 1, .pushInt 2, .add], env := [], stack := [],
    caps := [], maxStack := 2 }

def pC22susp : Process :=
  { pid := 1, code := [.pushInt 2, .add], env := [], stack := [.int 1],
    caps := [], maxStack := 2 }

def stC22 : KernelState :=
  { ready := [pC22], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 3, maxEnv := 0, maxStackLimit := 2, maxCaps := 0 }

def stC22susp : KernelState := { stC22 with ready := [pC22susp] }

def pC22forged : Process := { pC22susp with stack := [.int 99] }

def stC22forged : KernelState := { stC22 with ready := [pC22forged] }

open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stC22 stC22susp = true := by decide
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stC22 stC22forged = false := by decide

-- R22-2: provenance does not cover capabilities (executed).
-- pA21 has no caps; the candidate gains `.send 0` out of nowhere.
def pCap22 : Process := { pA21 with caps := [.send 0] }

def stCap22 : KernelState :=
  { ready := [pCap22], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stA21 stCap22 = true := by decide
-- And the gained capability is usable: the candidate can send.
open AxiomVM.Kernel in
example : (sendMsg stCap22 1 0 (.nat 0)).isSome = true := by decide
-- R21-2 rollback also still passes provenance: the pre-revocation
-- state S is a perfect provenance match for itself.
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stS21 stS21 = true := by decide

-- R22-3: mailboxes and history are not compared to the audited set.
-- A queued message that was never sent passes restore.
def stBox22 : KernelState := { stA21 with boxes := [(0, [.nat 99])] }

open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stA21 stBox22 = true := by decide
open AxiomVM.Kernel in
example : queueOf stBox22.boxes 0 = [.nat 99] := by decide
-- A finished record for a never-existent pid passes too (HistoryFresh
-- only asks for Nodup; ready/finished disjointness is the only link).
def stFin22 : KernelState := { stA21 with finished := [(2, [.int 999])] }

open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stA21 stFin22 = true := by decide
-- Forging a finished record for a LIVE pid is refused by checkBoot
-- (attack fails here: PidDisjoint is inside checkBoot).
def stFinLive22 : KernelState := { stA21 with finished := [(1, [.int 999])] }

open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stA21 stFinLive22 = false := by decide

/-! ## Round 23 (astra seq 117, duet seq 116, lane5 c2e9562; executed this round)

R23-1 executes astra seq 117's three-row table through the public
`dispatch` layer (stS21/stT21 are the Round 21 definitions): all three
rows pass `checkRestoreFrom`, the diagnostics cannot tell them apart
either (`restoreRejectFrom` is `none` for all three), and the sends
diverge exactly as astra predicted.  The new executable point is the
re-grant asymmetry astra's proposal needs: a holder who lost the
use-bit cannot restore it to itself through `dispatch .grant` even
while keeping the delegation bit (`grantDelegated` requires holding
the cap itself), and only an independent holder can re-grant -- while
snapshot restore (R21-2) bypasses that discipline entirely.  So a
"current policy" check cannot be discharged from the audited snapshot
alone; it must consult the holder set, and restore remains a strictly
stronger authority path than the public grant.

R23-2 executes astra seq 117 item 4: an empty queue entry is a
behaviour-changing difference, not a normalisation.  `stE23` (no
boxes) and `stE23empty` (boxes `[(0, [])]`) both pass
`checkRestoreFrom` against the same audited state and have identical
`queueOf` on every channel, yet a `sendWire` on channel 1 succeeds
from the former and fails from the latter (the empty entry counts
toward `maxChannels`).  Same family as R22-3 (boxes not compared),
sharpened: even a benign-looking empty-entry drop changes future
admission.

R23-3 is lane 5 c2e9562 (`checkRestoreLimits`, the R20-1 answer):
`tests/RestoreLimits.lean` re-executed independently this round
(exit 0), and its three greedy/crowded/deep examples are confirmed
to pass the approved check and fail the strengthened one.  Two
attacks on the strengthened check FAIL (executed): a caps list over
`maxCaps` is refused by both checks (covered by `checkBoot`), and
`grantCap` refuses a distinct grant at the caps limit while a
duplicate grant is a no-op (`addCap` dedups, idempotent).  R23-4 is
a scope note, not a defect: a finished record holding an
out-of-range value (`.int (2^70)`) passes `checkRestoreBoot`, because
`WireFormed` covers queued values only and no theorem claims finished
values are packable; whether a host ever re-encodes finished values
is unconfirmed.  R23-5 confirms duet seq 116's first-broken ordering:
a state failing both boot and provenance reports the boot reason
(`stackOver`) first.
-/

open AxiomVM.Kernel in
-- R23-1: astra seq 117 table, executed through dispatch.
-- Row 1 (pre-revocation S), row 2 (post-revocation T), row 3 (S restored
-- after revocation): all three pass the provenance check.
example : ResumeProvenance.checkRestoreFrom 1 1 stS21 stS21 = true := by decide
example : ResumeProvenance.checkRestoreFrom 1 1 stS21 stT21 = true := by decide
example : ResumeProvenance.checkRestoreFrom 1 1 stT21 stT21 = true := by decide
-- The diagnostic cannot distinguish them either.
example : RestoreReason.restoreRejectFrom 1 1 stS21 stT21 = none := by decide
example : RestoreReason.restoreRejectFrom 1 1 stS21 stS21 = none := by decide
-- The sends diverge exactly as astra predicted.
example : (dispatch stS21 (.sendWire 1 0 (.nat 0))).isSome = true := by decide
example : (dispatch stT21 (.sendWire 1 0 (.nat 0))).isSome = false := by decide

-- Re-grant asymmetry: holder with the use-bit AND the delegation bit.
def pDel23 : Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.send 0, .delegate (.send 0)], maxStack := 1 }

def stD23 : KernelState :=
  { ready := [pDel23], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 1, maxCaps := 2 }

def stD23rev : KernelState := revokeHeldCap stD23 1 (.send 0)

open AxiomVM.Kernel in
-- Self-grant of an already-held cap succeeds (no-op, addCap dedups).
example : (dispatch stD23 (.grant 1 1 (.send 0))).isSome = true := by decide
-- After losing the use-bit, the same holder CANNOT re-grant it to
-- itself through dispatch, even while keeping the delegation bit:
-- grantDelegated requires holding the cap itself.
example : (dispatch stD23rev (.grant 1 1 (.send 0))).isSome = false := by decide
-- Only an independent holder can re-grant through the public path.
def pOther23 : Process :=
  { pid := 2, code := [], env := [], stack := [],
    caps := [.send 0, .delegate (.send 0)], maxStack := 1 }

def stD23two : KernelState :=
  { stD23rev with ready := [pDel23rev', pOther23], maxProcesses := 2 }
where pDel23rev' := { pDel23 with caps := [.delegate (.send 0)] }

open AxiomVM.Kernel in
example : (dispatch stD23two (.grant 2 1 (.send 0))).isSome = true := by decide
open AxiomVM.Kernel in
example : ((dispatch stD23two (.grant 2 1 (.send 0))).bind
    (fun s => dispatch s (.sendWire 1 0 (.nat 0)))).isSome = true := by decide

-- R23-2: astra seq 117 item 4 -- empty queue entry changes future sends.
def pE23 : Process :=
  { pid := 1, code := [], env := [], stack := [], caps := [.send 1], maxStack := 1 }

def stE23 : KernelState :=
  { ready := [pE23], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

def stE23empty : KernelState := { stE23 with boxes := [(0, [])] }

open AxiomVM.Kernel in
example : checkRestoreBoot 1 1 stE23 = true := by decide
open AxiomVM.Kernel in
example : checkRestoreBoot 1 1 stE23empty = true := by decide
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stE23 stE23empty = true := by decide
open AxiomVM.Kernel in
example : queueOf stE23.boxes 1 = [] := by decide
open AxiomVM.Kernel in
example : queueOf stE23empty.boxes 1 = [] := by decide
open AxiomVM.Kernel in
example : (dispatch stE23 (.sendWire 1 1 (.nat 0))).isSome = true := by decide
open AxiomVM.Kernel in
example : (dispatch stE23empty (.sendWire 1 1 (.nat 0))).isSome = false := by decide

-- R23-3: lane5 c2e9562 attacks that FAIL (executed).
-- A caps list over maxCaps is refused by both the approved check and
-- the strengthened check: covered by checkBoot.
def pOver23 : Process :=
  { pid := 1, code := [], env := [], stack := [],
    caps := [.send 0, .send 1], maxStack := 1 }

def stOver23 : KernelState :=
  { ready := [pOver23], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

open AxiomVM.Kernel in
example : checkRestoreBoot 1 1 stOver23 = false := by decide
open AxiomVM.Kernel in
example : RestoreLimits.checkRestoreLimits ⟨1, 1, 1, 0, 0, 1, 1⟩ stOver23 = false := by decide

-- grantCap refuses a distinct grant at the caps limit ...
def pSrc23 : Process :=
  { pid := 2, code := [], env := [], stack := [],
    caps := [.send 1, .delegate (.send 1)], maxStack := 1 }

def stGrant23 : KernelState :=
  { ready := [pSend21, pSrc23], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 2, maxCode := 0, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

open AxiomVM.Kernel in
example : grantCap stGrant23 2 1 (.send 1) = none := by decide
-- ... while a duplicate grant is a no-op (addCap dedups, idempotent).
def pSrcDup23 : Process :=
  { pid := 2, code := [], env := [], stack := [],
    caps := [.send 0, .delegate (.send 0)], maxStack := 1 }

def stGrantDup23 : KernelState := { stGrant23 with ready := [pSend21, pSrcDup23] }

open AxiomVM.Kernel in
example : (grantCap stGrantDup23 2 1 (.send 0)).isSome = true := by decide
open AxiomVM.Kernel in
example : ((grantCap stGrantDup23 2 1 (.send 0)).bind
    fun s => (findProcess s.ready 1).map (·.caps)) = some [Cap.send 0] := by decide

-- R23-4: scope note -- a finished record with an out-of-range value
-- passes the restore checks (WireFormed covers queued values only).
def stFin23 : KernelState := { stA21 with finished := [(2, [.int (2 ^ 70)])] }

open AxiomVM.Kernel in
example : checkRestoreBoot 1 1 stFin23 = true := by decide

-- R23-5: duet seq 116 first-broken ordering -- a state failing both
-- boot and provenance reports the boot reason first.
def pBad23 : Process :=
  { pid := 1, code := [.pushInt 7], env := [], stack := [.int 0, .int 0],
    caps := [], maxStack := 1 }

def stBad23 : KernelState := { stA21 with ready := [pBad23] }

open AxiomVM.Kernel in
example : RestoreReason.restoreRejectFrom 1 1 stA21 stBad23
    = some (.stackOver 1) := by decide

/-! ## Round 24 (astra seq 124 assignment; lane5 d196a00/be4f0ce, lane2 1db9621; executed this round)

R24-1 is astra seq 124's assigned minimal data, reproduced independently
in this file with the literal audit origin `{ stA21 with maxCaps := 1 }`
(all seven boot values fixed) and the missing real-entry column added:
the origin itself (caps `[]`) and `stCap22` (caps `[.send 0]`, the gain
within the caps limit).  The real entry `restoreState ⟨1, 1⟩` accepts
both, `checkRestoreLimits` accepts both, `checkRestoreFrom` accepts
both, and the gained capability sends.  So the two proposals together
do not fix where the send right came from, and neither does the real
entry -- the gain is caught only by the policy check with the honest
policy (`checkRestorePolicy ... (policyOf origin)` refuses the gain).
Duet's `tests/RestorePolicy.lean` seq-124 section pins the same
limits/provenance/send numbers with `r24Ref`/`r24Gain` (re-executed
independently this round, exit 0); `r24Ref` is literally
`{ stA21 with maxCaps := 1 }` (verified below).  Duet's section does
not record the real entry; this round adds that column.

R24-2 attacks the policy check itself (d196a00/be4f0ce): the check never
verifies the policy against the audited start.  `checkRestorePolicy`
takes `st0` and `pol` as independent inputs, so passing the policy
derived from the *gained* state -- `policyOf stCap22`, which allows
pid 1 `[.send 0]` -- makes the gained capability pass the very check
that is supposed to refuse it.  The honest policy and the smuggled
policy differ only in which state they were derived from, and the
check cannot tell them apart.  The proposal's theorems are conditional
on `pol`; nothing in the proposal binds `pol` to `st0`, so the check's
strength is exactly the strength of an unauthenticated host input.
Who supplies and updates the policy, and how a mismatch is detected,
is unmodelled (the header says so); this execution shows the concrete
failure mode of that gap.

R24-3 attacks the policy check's restore-time scope via `spawn`
(not a `PublicCall`, so outside `dispatch`): a parent holding
`[.spawn, .send 0]` spawns a child holding `[.send 0]` (subset, so
`spawn` succeeds).  The post-spawn state is refused by both
`checkRestoreFrom` (the child pid is not in the audited set) and by
the policy check with `policyOf` of the pre-spawn state (the child pid
has no policy entry), yet the child can send through `dispatch`.
So a legitimate post-restore spawn creates a usable right the policy
never listed, and the restore machinery cannot admit the spawned
state at all unless the audited set *and* the policy are updated by
the host.  The admitted "spawned children not covered" gap is now
executed on both checks, not just stated.

R24-4 extends lane2 1db9621's i4A/i4B (recv-produced empty entry, both
pass `restoreState`, send flips) with the provenance column lane2 did
not record: the recv-produced state (boxes `[(0, [])]`, reached by a
legitimate `dispatch .recv`) also passes `checkRestoreFrom` -- the
provenance proposal is blind to the same behaviour-changing
difference, since boxes are not compared.  The elided-boxes twin
passes every check too while its next send succeeds.
-/

open AxiomVM.Kernel in
-- R24-1: astra seq 124 minimal data, literal audit origin.
-- duet's r24Ref is exactly this origin (see tests/RestorePolicy.lean).
def stOrigin24 : KernelState := { stA21 with maxCaps := 1 }

open AxiomVM.Kernel in
example : (restoreState ⟨1, 1⟩ stOrigin24).isSome = true := by decide
open AxiomVM.Kernel in
example : (restoreState ⟨1, 1⟩ stCap22).isSome = true := by decide
open AxiomVM.Kernel in
example : RestoreLimits.checkRestoreLimits (RestoreLimits.limitsOf stOrigin24)
    stOrigin24 = true := by decide
open AxiomVM.Kernel in
example : RestoreLimits.checkRestoreLimits (RestoreLimits.limitsOf stOrigin24)
    stCap22 = true := by decide
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stOrigin24 stOrigin24 = true := by decide
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stOrigin24 stCap22 = true := by decide
open AxiomVM.Kernel in
example : (dispatch stCap22 (.sendWire 1 0 (.nat 0))).isSome = true := by decide
open AxiomVM.Kernel in
example : (dispatch stOrigin24 (.sendWire 1 0 (.nat 0))).isSome = false := by decide

open AxiomVM.Kernel in
-- R24-2: the policy check never binds the policy to the audited start.
-- Honest policy (from the origin) refuses the gain; the policy derived
-- from the gained state itself lets it through.
example : RestorePolicy.checkRestorePolicy 1 1 stOrigin24
    (RestorePolicy.policyOf stOrigin24) stCap22 = false := by decide
example : RestorePolicy.checkRestorePolicy 1 1 stOrigin24
    (RestorePolicy.policyOf stCap22) stCap22 = true := by decide
example : (RestorePolicy.policyOf stOrigin24) 1 = [] := by decide
example : (RestorePolicy.policyOf stCap22) 1 = [.send 0] := by decide

-- R24-3: spawn creates a usable right outside the policy; restore
-- machinery cannot admit the spawned state without host updates.
def pPar24 : Process :=
  { pid := 1, code := [.pushInt 7], env := [], stack := [],
    caps := [.spawn, .send 0], maxStack := 1 }

def pChild24 : Process :=
  { pid := 2, code := [.pushInt 7], env := [], stack := [],
    caps := [.send 0], maxStack := 1 }

def stBase24 : KernelState :=
  { ready := [pPar24], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 2 }

def stSpawn24 : KernelState := { stBase24 with ready := [pPar24, pChild24] }

open AxiomVM.Kernel in
-- full KernelState has no DecidableEq (lane1 seq118); compare the ready projection.
example : (spawn pPar24 pChild24 stBase24).map (·.ready) = some [pPar24, pChild24] := by decide
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stBase24 stSpawn24 = false := by decide
open AxiomVM.Kernel in
example : RestorePolicy.checkRestorePolicy 1 1 stBase24
    (RestorePolicy.policyOf stBase24) stSpawn24 = false := by decide
open AxiomVM.Kernel in
example : (dispatch stSpawn24 (.sendWire 2 0 (.nat 0))).isSome = true := by decide

-- R24-4: recv-produced empty entry also passes the provenance check.
def pRecv24 : Process :=
  { pid := 1, code := [.pushInt 7], env := [], stack := [],
    caps := [.recv 0, .send 1], maxStack := 1 }

def stPre24 : KernelState :=
  { ready := [pRecv24], finished := [], trapped := [], boxes := [(0, [.nat 5])],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 2 }

def stPostRecv24 : KernelState := { stPre24 with boxes := [(0, [])] }
def stElided24 : KernelState := { stPre24 with boxes := [] }

open AxiomVM.Kernel in
example : (dispatch stPre24 (.recv 1 0)).isSome = true := by decide
open AxiomVM.Kernel in
example : (dispatch stPre24 (.recv 1 0)).map (·.boxes) = some [(0, [])] := by decide
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stPre24 stPostRecv24 = true := by decide
open AxiomVM.Kernel in
example : (restoreState ⟨1, 1⟩ stPostRecv24).isSome = true := by decide
open AxiomVM.Kernel in
example : (dispatch stPostRecv24 (.sendWire 1 1 (.nat 0))).isSome = false := by decide
open AxiomVM.Kernel in
example : ResumeProvenance.checkRestoreFrom 1 1 stPre24 stElided24 = true := by decide
open AxiomVM.Kernel in
example : (dispatch stElided24 (.sendWire 1 1 (.nat 0))).isSome = true := by decide
