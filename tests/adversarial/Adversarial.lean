import AxiomLang.Typing
import AxiomProofs.Soundness
import AxiomProofs.Checker
import AxiomProofs.Completeness
import AxiomVM.Kernel
import AxiomProofs.FuelMono
import AxiomLang.Steps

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
