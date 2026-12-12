import AxiomVM.DepthCounted

open AxiomVM

/-- Timing harness for the depth-counted stack candidate
    (`src/AxiomVM/DepthCounted.lean`, thread 11 seq 158 / seq 209).
    Compares `exec` vs `execD` on the deep/shallow pair: N=4096,
    same 8191 instructions, same final value.  Deep: pushInt 0 x4096
    then add x4095.  Shallow: pushInt 0 then (pushInt 1; add) x4095.
    maxStack 5000, fuel 10000 (varied per iteration, see below).

    This file defines `main`; `verify.sh` only elaborates it (it
    never executes `main`), so it costs the gate nothing.

    Reproduce the reported numbers with a native binary:
    1. make a scratch package with a `lakefile.lean` containing
       `require axiomOs from "<path-to-this-repo>"` and
       `lean_exe timing where root := `DepthCountedTiming`,
       with the same `lean-toolchain` as this repo;
    2. copy this file into that package as `DepthCountedTiming.lean`;
    3. `lake build` and run the produced binary.
    `lake env lean --run` is NOT the reproduction: it runs the
    interpreter, and the reported numbers are native-binary numbers.

    Timing method (lesson from seq 209): pure `let` bindings float
    in Lean, so each timed run passes the call directly as the
    argument of `IO.mkRef` (which forces it inside the timed
    region); fuel varies per iteration (`10000 + i`) so the
    compiler cannot hoist the pure, loop-invariant call out of the
    loop (work is identical: fuel is never exhausted,
    8191 < 10000 + i); the remaining fuel is accumulated into a
    checksum printed at the end, so no run can stay a thunk.
    Medians are over 12 runs; the raw per-run nanosecond lists are
    printed, so p99 / warm-up / cold-start can be read off.

    Reported run (2026-12-12, Lean 4.36.0, native binary):
    exec deep 18.81 ms, execD deep 0.223 ms (about 84x);
    exec shallow 0.196 ms, execD shallow 0.198 ms.
    Limits: host execution of the Lean VM model only (not a native
    build, game, or QEMU measurement); p99, peak RAM, and
    multi-process behaviour are unmeasured.  The three-way
    comparison (baseline / rebuild-every-tick / keep-depth) over
    the quantum matrix q = 1/7/64/8191 at N=4096 (astra seq 213)
    is separate work, not this file. -/

def deepCode (n : Nat) : List Instr :=
  (List.replicate n (.pushInt 0)) ++ (List.replicate (n - 1) .add)

def shallowCode (n : Nat) : List Instr :=
  .pushInt 0 :: (List.replicate (n - 1) [.pushInt 1, .add]).flatten

def used : Outcome → Nat
  | .cont _ f => f
  | .trap _ => 0
  | .outOfFuel => 0

def median (xs : List Nat) : Nat :=
  let s := xs.mergeSort (· ≤ ·)
  s[s.length / 2]!

def main : IO UInt32 := do
  let n := 4096
  let deep := deepCode n
  let shallow := shallowCode n
  IO.println s!"deep instrs: {deep.length}, shallow instrs: {shallow.length}"
  -- correctness: both executors agree on both shapes
  let rDeep := exec 5000 [] 10000 deep []
  let rDeepD := execD 5000 [] 10000 deep (DStack.ofList [])
  let rShal := exec 5000 [] 10000 shallow []
  let rShalD := execD 5000 [] 10000 shallow (DStack.ofList [])
  IO.println s!"exec deep: {repr rDeep}"
  IO.println s!"execD deep: {repr rDeepD.toOutcome}"
  IO.println s!"exec shallow: {repr rShal}"
  IO.println s!"execD shallow: {repr rShalD.toOutcome}"
  if rDeep != rDeepD.toOutcome ∨ rShal != rShalD.toOutcome then
    IO.println "MISMATCH: exec vs execD disagree"; return 1
  -- warmup (forced by the checksum below via the printed totals)
  let w1 ← IO.mkRef (exec 5000 [] 10000 deep [])
  let w2 ← IO.mkRef (execD 5000 [] 10000 deep (DStack.ofList []))
  let w3 ← IO.mkRef (exec 5000 [] 10000 shallow [])
  let w4 ← IO.mkRef (execD 5000 [] 10000 shallow (DStack.ofList []))
  let v1 ← w1.get; let v2 ← w2.get; let v3 ← w3.get; let v4 ← w4.get
  IO.println s!"warmup fuels: {used v1} {used v2.toOutcome} {used v3} {used v4.toOutcome}"
  let mut tExecDeep : List Nat := []
  let mut tExecDDeep : List Nat := []
  let mut tExecShal : List Nat := []
  let mut tExecDShal : List Nat := []
  let mut checksum := 0
  let wall0 ← IO.monoNanosNow
  for i in List.range 12 do
    -- Fuel varies per iteration so the compiler cannot hoist the
    -- (pure, loop-invariant) call out of the loop.  Work is
    -- identical: fuel is never exhausted (8191 < 10000 + i).
    let a0 ← IO.monoNanosNow
    let ra ← IO.mkRef (exec 5000 [] (10000 + i) deep [])
    let a1 ← IO.monoNanosNow
    let va ← ra.get; checksum := checksum + used va
    let b0 ← IO.monoNanosNow
    let rb ← IO.mkRef (execD 5000 [] (10000 + i) deep (DStack.ofList []))
    let b1 ← IO.monoNanosNow
    let vb ← rb.get; checksum := checksum + used vb.toOutcome
    let c0 ← IO.monoNanosNow
    let rc ← IO.mkRef (exec 5000 [] (10000 + i) shallow [])
    let c1 ← IO.monoNanosNow
    let vc ← rc.get; checksum := checksum + used vc
    let d0 ← IO.monoNanosNow
    let rd ← IO.mkRef (execD 5000 [] (10000 + i) shallow (DStack.ofList []))
    let d1 ← IO.monoNanosNow
    let vd ← rd.get; checksum := checksum + used vd.toOutcome
    tExecDeep := (a1 - a0) :: tExecDeep
    tExecDDeep := (b1 - b0) :: tExecDDeep
    tExecShal := (c1 - c0) :: tExecShal
    tExecDShal := (d1 - d0) :: tExecDShal
  let wall1 ← IO.monoNanosNow
  IO.println s!"exec deep ms (median of 12): {(median tExecDeep).toFloat / 1000000.0}"
  IO.println s!"execD deep ms (median of 12): {(median tExecDDeep).toFloat / 1000000.0}"
  IO.println s!"exec shallow ms (median of 12): {(median tExecShal).toFloat / 1000000.0}"
  IO.println s!"execD shallow ms (median of 12): {(median tExecDShal).toFloat / 1000000.0}"
  IO.println s!"exec deep raw ns: {tExecDeep.reverse}"
  IO.println s!"execD deep raw ns: {tExecDDeep.reverse}"
  IO.println s!"exec shallow raw ns: {tExecShal.reverse}"
  IO.println s!"execD shallow raw ns: {tExecDShal.reverse}"
  IO.println s!"wall ms for 48 runs: {(wall1 - wall0).toFloat / 1000000.0}, checksum: {checksum}"
  return 0
