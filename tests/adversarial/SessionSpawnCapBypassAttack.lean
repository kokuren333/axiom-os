import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry

/-! Lane 3 round 63 adversarial, CLOSED in round 64 (R64-4):
    sessionSpawn never re-checked the weight cap -- the over-cap
    artifact refused at boot was admitted at spawn (executed with
    Lean 4.36.0; base 40816dc).

    CLOSURE (round 64, lane 2 round 63 addendum `b73e1e6`): lane 2
    added the same cap comparison to `sessionSpawn` that
    `sessionBoot` makes, so the over-cap artifacts `art23` /
    `art1000` are now refused at spawn exactly as at boot. The
    four pins below that asserted the bypass ((B1), (B2), (C))
    therefore fail at `b73e1e6` -- confirmed here (`lake env
    lean` exit 1 before the rewrite, same failure lane 2 round
    64 `ca2218e` reports) -- and are rewritten to assert the
    closure. The original bypass is preserved as history in git
    (`8d3287f`) and in ANTITHESIS §XXX; this file now pins that
    the spawn door is shut. This is a closure record, not a
    weakening of the specification: the fix is lane 2's
    (Ren-approved direction, astra seq426 §2), and lane 3
    verifies it rather than repairing it.

    The finding as originally executed (base 40816dc): the
    session had TWO entries and the cap was enforced at exactly
    one of them. `sessionSpawn` took a `CheckedArtifact` and
    handed its code straight to `spawn`, never comparing
    `a.weightBound` against `sessionCap`: boot refused `art23`
    (weightBound 23 > sessionCap 20), spawn admitted the SAME
    artifact (`isSome = true`, also for `art1000`), and the
    spawned child ran to completion (two round-robin ticks,
    both at value 8). Lane 2's own test file
    (`tests/SessionEntryPrototype.lean`) only ever spawned
    `art20` (within cap); no over-cap spawn was pinned there.

    `ones21` / `weight_ones21` / `codeSmallCompiled` /
    `parentSpawn` / `stSpawnBase` are copied from lane 2's
    `tests/SessionEntryPrototype.lean` (never edited there);
    this file copies, never edits. No `src/` or `proofs/` file
    is changed by this file.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

/-- The R21-3 term (copied from lane 2's test file). -/
def ones21x : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21x n) (.litInt 1)

theorem weight_ones21x : ∀ n, Raw.weight (ones21x n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21x, Raw.weight, ih]; omega

/-- Exact compile output of `ones21x 7` (copied). -/
def codeSmallCompiled63x : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

set_option maxRecDepth 10000 in
/-- The cap-23 artifact for `ones21x 7` (copied). -/
def art23x : CheckedArtifact where
  raw := ones21x 7
  weightBound := 23
  hweight := by decide
  code := codeSmallCompiled63x
  hcode := by decide

set_option maxRecDepth 10000 in
/-- The cap-1000 artifact for the same Raw and code (copied). -/
def art1000x : CheckedArtifact where
  raw := ones21x 7
  weightBound := 1000
  hweight := by decide
  code := codeSmallCompiled63x
  hcode := by decide

/-- Parent process in the session state (copied from lane 2's
    test file): holds `spawn` plus first- and second-level
    delegate rights. -/
def parentSpawn63x : Process :=
  { pid := 1, code := codeSmallCompiled63x, env := [], stack := [],
    caps := [Cap.spawn, Cap.delegate (Cap.send 0),
             Cap.delegate (Cap.delegate (Cap.send 0))],
    maxStack := 9 }

/-- Session base state for the spawn pins (copied): the parent
    resident, limits matching `bootCfg`, room for one more
    process. -/
def stSpawnBase63x : KernelState :=
  { ready := [parentSpawn63x], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 15, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 3 }

/-- §0. The boot path is NOT broken: the over-cap artifact is
    refused at `sessionBoot`, re-executed from lane 2's pin. -/
example : sessionBoot art23x = none := by decide
example : sessionBoot art1000x = none := by decide

/-- The within-cap control artifact for `ones21x 6` (copied
    shape from lane 2's test file): bound 20, 13 instructions. -/
def codeOnes6Compiled63x : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

set_option maxRecDepth 10000 in
/-- The legitimate cap-20 artifact for `ones21x 6`. -/
def art20x : CheckedArtifact where
  raw := ones21x 6
  weightBound := 20
  hweight := by decide
  code := codeOnes6Compiled63x
  hcode := by decide

/-- (B1-closed, R64-4) The spawn path now refuses the SAME
    over-cap artifact `sessionBoot` refuses: `sessionSpawn`
    with `art23` fails (`isSome = false`). The cap comparison
    `sessionBoot` makes is now present in `sessionSpawn`
    (lane 2 round 63 addendum `b73e1e6`). -/
example : ((bootSession stSpawnBase63x).map
    (fun s => (sessionSpawn s parentSpawn63x art23x 2 []).isSome))
    = some false := by decide

/-- (B2-closed, R64-4) Even the bound-1000 artifact is refused
    at spawn now. -/
example : ((bootSession stSpawnBase63x).map
    (fun s => (sessionSpawn s parentSpawn63x art1000x 2 []).isSome))
    = some false := by decide

/-- (C-closed, R64-4) No child is spawned from the over-cap
    artifact, so there is no child to run: `sessionSpawn`
    returns `none` (flattened with `bind`; the outer `map`
    would give `some none`, whose `KernelState` equality is
    undecidable). -/
example : ((bootSession stSpawnBase63x).bind
    (fun s => sessionSpawn s parentSpawn63x art23x 2 [])).isSome
    = false := by decide

/-- Control: the within-cap artifact still spawns (the fix
    refuses only over-cap artifacts; it does not close the
    spawn entry itself). -/
example : ((bootSession stSpawnBase63x).map
    (fun s => (sessionSpawn s parentSpawn63x art20x 2 []).isSome))
    = some true := by decide
