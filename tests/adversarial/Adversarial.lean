import AxiomLang.Typing
import AxiomProofs.Soundness
import AxiomProofs.Checker
import AxiomProofs.Completeness
import AxiomVM.Kernel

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

The capability theorems are about the `Process` *values* handed to
`spawn` / `sendMsg` / `recvMsg`.  Nothing checks that such a value is
a process that exists in the kernel state, so authority can be
fabricated by constructing the value.  These examples pin that down;
see `spec/ANTITHESIS.md` §H.  They do not refute
`spawn_no_amplify` / `sendMsg_requires_cap` as stated -- they show
the statements quantify over caller-supplied values, not over
processes in `KernelState`. -/

open AxiomVM.Kernel

private def forgedParent : Process :=
  { pid := 99, code := [], env := [], stack := [],
    caps := [.spawn, .send 7, .recv 7], maxStack := 4 }

private def emptyState : KernelState :=
  { ready := [], finished := [], trapped := [] }

-- Attack SUCCEEDED: a parent that exists nowhere in the (empty)
-- kernel state spawns a child holding send/recv on channel 7.
example :
    (spawn forgedParent
      { pid := 1, code := [], env := [], stack := [],
        caps := [.send 7, .recv 7], maxStack := 4 }
      emptyState).map (fun st => st.ready.map Process.caps)
      = some [[.send 7, .recv 7]] := by decide

-- Attack SUCCEEDED: duplicate pid.  The child reuses pid 1 already
-- present in `ready`; `tick_caps_preserved`'s existential pid match
-- is then ambiguous between the two processes.
example :
    let resident : Process :=
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [resident], finished := [], trapped := [] }
    (spawn forgedParent
      { pid := 1, code := [], env := [], stack := [],
        caps := [], maxStack := 4 } st).map
        (fun st' => st'.ready.map Process.pid)
      = some [1, 1] := by decide

-- Attack SUCCEEDED: child admitted with stack already over its own
-- bound (3 values, maxStack 0).  `execPartial_stack_bound` assumes
-- the bound initially; spawn does not establish it.
example :
    (spawn forgedParent
      { pid := 2, code := [], env := [],
        stack := [.nat 1, .nat 2, .nat 3], caps := [], maxStack := 0 }
      emptyState).map
        (fun st => st.ready.map
          (fun p => (p.stack.length, p.maxStack)))
      = some [(3, 0)] := by decide

-- Attack SUCCEEDED: fabricated sender/receiver.  Neither process is
-- in any kernel state (mailboxes are not even part of KernelState),
-- yet send succeeds and a fabricated receiver steals the message.
example :
    (sendMsg forgedParent 7 (.nat 42) []).map
        (fun boxes => queueOf boxes 7)
      = some [.nat 42] := by decide
example :
    (recvMsg forgedParent 7 [(7, [.nat 42])]).map Prod.fst
      = some (.nat 42) := by decide

-- Attack SUCCEEDED: duplicate channel entries shadow messages.
-- With two entries for channel 7, receive takes the first queue's
-- head and the second queue's message becomes unreachable
-- (queueOf reports empty): loss, despite recvMsg_fifo.
example :
    (recvMsg forgedParent 7 [(7, [.nat 1]), (7, [.nat 2])]).map
        (fun r => (r.1, queueOf r.2 7))
      = some (.nat 1, []) := by decide
-- Sending likewise appends only to the first entry; the shadowed
-- [.nat 2] is invisible to queueOf afterwards.
example :
    (sendMsg forgedParent 7 (.nat 3) [(7, [.nat 1]), (7, [.nat 2])]).map
        (fun boxes => queueOf boxes 7)
      = some [.nat 1, .nat 3] := by decide

-- Attack SUCCEEDED: quantum 0 makes no progress, forever.  After
-- 10 ticks the process is still ready with its code unexecuted and
-- nothing finished; no progress/liveness theorem excludes this.
example :
    let p : Process :=
      { pid := 1, code := [.pushNat 1], env := [], stack := [],
        caps := [], maxStack := 4 }
    let st : KernelState :=
      { ready := [p], finished := [], trapped := [] }
    (runTicks 0 10 st).ready.map Process.pid = [1]
      ∧ (runTicks 0 10 st).finished = []
      ∧ (runTicks 0 10 st).ready.map Process.code
          = [[.pushNat 1]] := by decide

-- Queue bound: 20 sends all succeed and accumulate (bound absence
-- is disclosed in spec/KERNEL.md; pinned here so a future bound is
-- a visible behaviour change, not a silent one).
private def spam : Nat → Mailboxes
  | 0 => []
  | n + 1 =>
      match sendMsg forgedParent 7 (.nat n) (spam n) with
      | some boxes => boxes
      | none => spam n

example : (queueOf (spam 20) 7).length = 20 := by decide

/-! Attacks that FAILED in round 3 (scope: the stated theorems):
amplified spawn is rejected, a process without the channel cap can
neither send nor receive, and receiving does not touch other
channels. -/
example :
    (spawn forgedParent
      { pid := 3, code := [], env := [], stack := [],
        caps := [.send 8], maxStack := 4 } emptyState).isNone
      = true := by decide
example :
    let outsider : Process :=
      { pid := 4, code := [], env := [], stack := [],
        caps := [.send 8, .recv 8], maxStack := 4 }
    (sendMsg outsider 7 (.nat 1) []).isNone = true
      ∧ (recvMsg outsider 7 [(7, [.nat 1])]).isNone = true := by
  decide
