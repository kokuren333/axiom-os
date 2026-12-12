/-! # Restore-check comparison counts (lane 1, astra seq 124 並行・調査49)

Correction of the linear claim in `spec/RESEARCH.md` (49): "the
check is O(n) in state size" was asserted without a basis.  This
file pins a *counting model* — the number of equality comparisons
the decidable checks perform on all-success inputs — by varying
ready count, history length and queued-value count independently.
It does NOT prove an asymptotic bound: the model is a reading of
the code plus Lean's `decide` instances, and measurement alone
never settles an asymptotic claim.  The asymptotic upper bound of
`restoreCheck` stays unconfirmed until a bound proof exists.

## Counting model

Each Nat/Pid equality test is counted once.  Basis, read from the
code (`src/AxiomVM/Kernel.lean` `checkBoot`,
`src/AxiomVM/Restore.lean` `restoreCheck`):

- `List.Nodup`'s `decide` instance is pairwise: `n * (n - 1) / 2`
  comparisons on an all-distinct list.  Applies to the ready-pid
  list, the box-key list, and the finished+trapped history list.
- `x ∈ l`'s `decide` instance is a linear scan: up to `l.length`
  comparisons, and the full scan on all-success inputs (the pid is
  absent from finished/trapped).  Applies once per ready pid
  against finished and against trapped.
- `boxes.all (fun e => e.2.all (fun v => (packValue v).isSome))`
  performs one `packValue` test per queued value `V`.

Not counted: list traversals that perform no equality test
(`List.length`, `List.map`), and the `decide` reduction cost of
the kernel itself.  The numbers below are model counts, not
wall-clock measurements.

| ready R | boxes B | history F+T | queued values V | `checkBoot` comparisons | `restoreCheck` extra | total |
|---|---|---|---|---|---|---|
| 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| 10 | 1 | 0 | 0 | 45 | 0 | 45 |
| 1 | 1 | 10 | 0 | 10 | 45 | 55 |
| 1 | 1 | 0 | 100 | 0 | 100 | 100 |
| 10 | 1 | 10 | 100 | 145 | 145 | 290 |
| 100 | 1 | 100 | 1000 | 14950 | 5950 | 20900 |

Reading: the ready-count term is quadratic (`R * (R - 1) / 2`),
the history term is quadratic (`(F + T) * (F + T - 1) / 2`), the
ready×history term is a product (`R * (F + T)`), and the queued
values term is linear in `V`.  So even the model refutes a plain
"O(n) in state size" reading unless `n` is taken to already
include those products — which is exactly why the linear claim
was withdrawn: no single `n` and no bound proof were given.
-/

/-- Pairwise-comparison count of `List.Nodup`'s `decide` instance
    on an all-distinct list of length `n`. -/
def nodupCost (n : Nat) : Nat := n * (n - 1) / 2

/-- Equality comparisons in `checkBoot` for `R` ready processes,
    `B` channel entries, `F` finished and `T` trapped processes:
    ready-pid Nodup + box-key Nodup + per ready pid one scan of
    finished and one of trapped. -/
def checkBootCost (R B F T : Nat) : Nat :=
  nodupCost R + nodupCost B + R * (F + T)

/-- Extra comparisons `restoreCheck` adds over `checkBoot`:
    history Nodup over `F + T` pids, plus one `packValue` test
    per queued value `V`. -/
def restoreCheckExtraCost (F T V : Nat) : Nat :=
  nodupCost (F + T) + V

example : checkBootCost 1 1 0 0 = 0 := by decide
example : restoreCheckExtraCost 0 0 0 = 0 := by decide
example : checkBootCost 10 1 0 0 = 45 := by decide
example : checkBootCost 1 1 10 0 = 10 := by decide
example : restoreCheckExtraCost 10 0 0 = 45 := by decide
example : restoreCheckExtraCost 0 0 100 = 100 := by decide
example : checkBootCost 10 1 10 0 + restoreCheckExtraCost 10 0 100 = 290 := by decide
example : checkBootCost 100 1 100 0 + restoreCheckExtraCost 100 0 1000 = 20900 := by decide
