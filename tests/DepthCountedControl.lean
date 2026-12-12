import AxiomVM.DepthCounted

open AxiomVM

/-- Control for the depth comparison in `tests/DepthCountedTiming.lean`
    (thread 11 seq 344, astra "AxiomBench").

    Audit finding (confirmed by reading the old file, values kept
    intact there): the old file's docstring claims "same 8191
    instructions, same final value", but the two shapes differ in
    the final value.  Deep pushes 0 x4096 then adds x4095, so the
    final value is 0; shallow pushes 0 once then (push 1; add)
    x4095, so the final value is 4095.  The deep/shallow speed
    difference therefore cannot be attributed to depth alone.

    This control holds everything else fixed: both shapes push
    only 0, both run 8191 instructions, both end at final value 0.
    The only difference is the maximum stack depth (4096 vs 2).
      deepC n:    (pushInt 0) x n, then add x (n-1).
      shallowC n: pushInt 0, then (pushInt 0; add) x (n-1).
    At n = 4096 both are 8191 instructions; the pushed value
    sequence is all zeros in both; the final value is 0 in both.

    The final value, the consumed instruction count, and the stop
    reason are checked outside the timed region (before any
    timing loop runs); a mismatch returns 1.  Timing uses the
    method of `tests/DepthCountedTiming.lean`: 12 timed iterations
    in one process, each call passed directly to `IO.mkRef` (which
    forces it inside the timed region), fuel varied per iteration
    (`10000 + i`) so the compiler cannot hoist the pure call out
    of the loop (work is identical: fuel is never exhausted,
    8191 < 10000 + i), remaining fuel accumulated into a checksum.
    Medians are over 12 runs; the raw per-run nanosecond lists are
    printed, so p99 / warm-up / cold-start can be read off.

    Reproduce the reported numbers with a native binary (same
    scratch-package method as `tests/DepthCountedTiming.lean`):
    1. make a scratch package with a `lakefile.lean` containing
       `require «axiom-os» from "<path-to-this-repo>"` and
       `lean_exe control where root := `DepthCountedControl`,
       with the same `lean-toolchain` as this repo;
    2. copy this file into that package as `DepthCountedControl.lean`;
    3. `lake build` and run the produced binary.
    `lake env lean --run` is NOT the reproduction: it runs the
    interpreter, and the reported numbers are native-binary numbers.

    Limits: host execution of the Lean VM model only (not a native
    build, game, or QEMU measurement); p99, peak RAM, and
    multi-process behaviour are unmeasured.  The stability
    evaluation (short representative conditions, 1000+ runs each,
    independent processes, p50/p95/p99, peak RSS, timing interval)
    is separate follow-up work, not this file. -/

def deepC (n : Nat) : List Instr :=
  (List.replicate n (.pushInt 0)) ++ (List.replicate (n - 1) .add)

def shallowC (n : Nat) : List Instr :=
  .pushInt 0 :: (List.replicate (n - 1) [.pushInt 0, .add]).flatten

def finalVal : Outcome → Option Int
  | .cont [.int v] _ => some v
  | _ => none

def stopReason : Outcome → String
  | .cont _ _ => "cont"
  | .trap _ => "trap"
  | .outOfFuel => "outOfFuel"

def spent (fuel : Nat) : Outcome → Option Nat
  | .cont _ f => some (fuel - f)
  | _ => none

def used : Outcome → Nat
  | .cont _ f => f
  | .trap _ => 0
  | .outOfFuel => 0

def median (xs : List Nat) : Nat :=
  let s := xs.mergeSort (· ≤ ·)
  s[s.length / 2]!

def main : IO UInt32 := do
  let n := 4096
  let deep := deepC n
  let shallow := shallowC n
  IO.println s!"deep instrs: {deep.length}, shallow instrs: {shallow.length}"
  if deep.length != 8191 ∨ shallow.length != 8191 then
    IO.println "MISMATCH: instruction counts differ"; return 1
  -- correctness, outside the timed region: final value, consumed
  -- instructions, and stop reason must agree across all four runs.
  let rDeep := exec 5000 [] 10000 deep []
  let rDeepD := execD 5000 [] 10000 deep (DStack.ofList [])
  let rShal := exec 5000 [] 10000 shallow []
  let rShalD := execD 5000 [] 10000 shallow (DStack.ofList [])
  let outs := [rDeep, rDeepD.toOutcome, rShal, rShalD.toOutcome]
  IO.println s!"final values: {outs.map finalVal}"
  IO.println s!"spent (fuel 10000): {outs.map (spent 10000)}"
  IO.println s!"stop reasons: {outs.map stopReason}"
  if outs.any (fun o => finalVal o != some 0) then
    IO.println "MISMATCH: final value is not 0"; return 1
  if outs.any (fun o => spent 10000 o != some 8191) then
    IO.println "MISMATCH: consumed instructions are not 8191"; return 1
  if outs.any (fun o => stopReason o != "cont") then
    IO.println "MISMATCH: stop reason is not cont"; return 1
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
  IO.println s!"exec deepC ms (median of 12): {(median tExecDeep).toFloat / 1000000.0}"
  IO.println s!"execD deepC ms (median of 12): {(median tExecDDeep).toFloat / 1000000.0}"
  IO.println s!"exec shallowC ms (median of 12): {(median tExecShal).toFloat / 1000000.0}"
  IO.println s!"execD shallowC ms (median of 12): {(median tExecDShal).toFloat / 1000000.0}"
  IO.println s!"exec deepC raw ns: {tExecDeep.reverse}"
  IO.println s!"execD deepC raw ns: {tExecDDeep.reverse}"
  IO.println s!"exec shallowC raw ns: {tExecShal.reverse}"
  IO.println s!"execD shallowC raw ns: {tExecDShal.reverse}"
  IO.println s!"wall ms for 48 runs: {(wall1 - wall0).toFloat / 1000000.0}, checksum: {checksum}"
  return 0
