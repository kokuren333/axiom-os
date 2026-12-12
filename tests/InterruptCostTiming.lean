import AxiomVM.DepthPartial

open AxiomVM AxiomVM.Kernel

/-! Independent reproduction of dot's interrupt-cost timing
    (thread 11 seq 237, post 392), by lane 2.

    Dot's posted harness timed a pure `let` binding around the run;
    lane 2's seq 209 lesson is that plain `let` bindings can float a
    pure call out of the timed region (fake ~300 ns timings under
    `lake env lean --run`).  A first version of this file kept dot's
    one-shot shape with the call passed to `IO.mkRef` and still
    measured ~100-180 ns for `base deep q=1` (dot: 11.913 ms):
    a closed pure term is floated past the `stop` read to its first
    use.  This version therefore uses the method of
    `tests/DepthCountedTiming.lean` that did measure real time:
    12 timed iterations in one process, each call loop-variant
    through the iteration index (`cap = 4096 + i`, which cannot
    change the work: the deep stack never exceeds 4096, so the
    `length < maxStack` outcome is identical for every `i`), the
    call passed directly to `IO.mkRef`, and the remaining fuel /
    guard values accumulated into a printed checksum so no run can
    stay a thunk.  Medians are over the 12 in-process runs; run 6
    independent processes per condition and take the median of the
    medians, matching dot's protocol.

    Dot's reported medians (Lean 4.36.0, native binary, EPYC 9V74):
    deep, q=1: base 11.913 ms / rebuild 28.877 ms / carry 0.252 ms;
    q=7: 11.872 / 4.130 / 0.178; q=64: 11.877 / 0.577 / 0.177;
    q=8191: 13.556 / 0.313 / 0.344.  Shallow q=1: 0.301 / 0.355 /
    0.255 ms.

    Measured by this file (2026-12-12, same protocol, this VM:
    1.5 shared vCPU, so absolute ms run ~1.4-2.7x dot's; the
    ratios are the claim).  Median of 6 processes, each the median
    of 12 forced runs; all guards passed (value 4096, spent 8191,
    chunks (8191+q-1)/q):
    deep q=1: base 21.39 / rebuild 52.65 / carry 0.358 ms;
    q=7: 22.91 / 8.54 / 0.280; q=64: 22.26 / 1.59 / 0.353;
    q=8191: 18.97 / 0.339 / 0.332.  Shallow q=1: 0.491 / 0.578 /
    0.328 ms.  The headline ratio reproduces: rebuild/base at
    deep q=1 is 2.46x here vs dot's 2.42x ("about 2.4x"); at q=7
    rebuild is 0.37x base (dot 0.35x), at q=64 0.071x (dot
    0.049x); carry stays ~0.3 ms at every quantum on both hosts.
    Ordering (rebuild slowest at q=1, fastest at q=8191; carry
    flat) reproduces on both hosts.  Absolute ms are host-
    dependent and must not be quoted as the result.

    Reproduce with a native binary (same scratch-package method as
    `tests/DepthCountedTiming.lean`: `require axiomOs from
    "<path-to-this-repo>"`, `lean_exe` with root
    `InterruptCostTiming`, same `lean-toolchain`):
    `lake build timing` then run the binary once per condition as
    `timing base|rebuild|carry deep|shallow 4096 1|7|64|8191`,
    6 processes each, and take the median of the printed medians.
    `lake env lean --run` is NOT the reproduction.

    Limits: host execution of the Lean VM model only (not a native
    build, game, or QEMU measurement); p99, peak RAM, scheduler /
    queue cost, external restore, and real entry switching are
    unmeasured. -/

abbrev Res := List Value × Nat × Nat

def listRun (cap q : Nat) : Nat → List Instr → List Value → Nat → Nat → Option Res
  | 0, _, _, _, _ => none
  | k+1, c, s, spent, chunks => match execPartial cap [] q c s with
    | .done t u => some (t, spent+u, chunks+1)
    | .suspended rest t u => listRun cap q k rest t (spent+u) (chunks+1)
    | .trapped _ _ => none

def countedRun (cap q : Nat) (rebuild : Bool) :
    Nat → List Instr → DStack → Nat → Nat → Option Res
  | 0, _, _, _, _ => none
  | k+1, c, d, spent, chunks => match execPartialD cap [] q c d with
    | .done t u => some (t.vals, spent+u, chunks+1)
    | .suspended rest t u =>
      let next := if rebuild then DStack.ofList t.vals else t
      countedRun cap q rebuild k rest next (spent+u) (chunks+1)
    | .trapped _ _ => none

def median (xs : List Nat) : Nat :=
  let s := xs.mergeSort (· ≤ ·)
  s[s.length / 2]!

def main (args : List String) : IO UInt32 := do
  let [mode, shape, ns, qs] := args | return 2
  let some n := ns.toNat? | return 2
  let some q := qs.toNat? | return 2
  if n < 2 || q == 0 then return 2
  let c := if shape == "deep" then
      List.replicate n (.pushInt 1) ++ List.replicate (n-1) .add
    else .pushInt 1 :: (List.range (n-1)).foldl (fun s _ => .pushInt 1 :: .add :: s) []
  let len := c.length
  -- Correctness + warmup: one forced run of the same mode; the
  -- guard values are printed, so the run cannot be eliminated.
  let wref ← IO.mkRef (if mode == "base" then listRun n q len c [] 0 0
    else countedRun n q (mode == "rebuild") len c (DStack.ofList []) 0 0)
  let w ← wref.get
  let some ([.int v], spent, chunks) := w | return 3
  IO.println s!"warmup {mode} {shape} {n} {q} {v} {spent} {chunks}"
  if v != Int.ofNat n || spent != len || chunks != (len + q - 1) / q then return 1
  -- 12 timed iterations.  `cap = n + i` varies the call per
  -- iteration (so the compiler cannot hoist it out of the loop)
  -- without changing the work: the stack never exceeds n, so the
  -- `length < maxStack` outcome is identical for every `i`.
  let mut ts : List Nat := []
  let mut checksum := 0
  for i in List.range 12 do
    let t0 ← IO.monoNanosNow
    let r ← IO.mkRef (if mode == "base" then listRun (n + i) q len c [] 0 0
      else countedRun (n + i) q (mode == "rebuild") len c (DStack.ofList []) 0 0)
    let t1 ← IO.monoNanosNow
    let res ← r.get
    let some ([.int vv], sp, ch) := res | return 3
    checksum := checksum + sp + ch
    if vv != Int.ofNat n || sp != len || ch != (len + q - 1) / q then return 1
    ts := (t1 - t0) :: ts
  IO.println s!"{mode} {shape} {n} {q} median-ns {median ts} raw-ns {ts.reverse} checksum {checksum}"
  return 0
