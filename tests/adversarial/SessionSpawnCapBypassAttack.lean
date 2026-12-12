import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry

/-! Lane 3 round 63 adversarial: sessionSpawn never re-checks
    the weight cap -- the over-cap artifact refused at boot is
    admitted at spawn (executed with Lean 4.36.0; base 40816dc).

    Lane 2 round 62 builds the weight-binding session entry
    (astra t11 seq409 priority 1, R60-3 session path):
    `CheckedArtifact` bundles a `Raw`, the bound its inspection
    used, and the proofs tying them, and `sessionBoot` refuses
    any artifact whose `weightBound` exceeds the session cap
    (`sessionCap = 20`). The boot path is NOT broken (§0:
    `sessionBoot art23 = none`, re-executed; the bound check
    is sound because `hweight` forces `raw.weight ≤
    weightBound`, so a bound ≤ 20 really means weight ≤ 20).

    The finding is that the session has TWO entries and the cap
    is enforced at exactly one of them. `sessionSpawn`
    (SessionEntry.lean) takes a `CheckedArtifact` and hands its
    code straight to `spawn` -- it never compares
    `a.weightBound` against `sessionCap`:

    (A) Boot refuses the over-cap artifact `art23`
        (weightBound 23 > sessionCap 20).
    (B) Spawn admits the SAME artifact: `sessionSpawn` with
        `art23` succeeds (`isSome = true`), and with `art1000`
        (weightBound 1000) it succeeds too. The spawn entry
        does not look at the bound at all.
    (C) The spawned child runs to completion: two round-robin
        ticks finish the parent and then the child, both at
        value 8 -- the weight-23 program executes inside a
        cap-20 session.

    Lane 2's own test file (`tests/SessionEntryPrototype.lean`)
    only ever spawns `art20` (within cap); no over-cap spawn is
    pinned there, so this path was never exercised. The fix is
    lane 2's to build (re-check the bound in `sessionSpawn`,
    the same comparison `sessionBoot` already makes) -- not
    lane 3's to fix. Until then the session entry closes the
    boot door and leaves the spawn door open, and the R62-2
    bypass survives in session clothing.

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

/-- (B1) The spawn path admits the SAME over-cap artifact:
    `sessionSpawn` with `art23` succeeds. The cap comparison
    `sessionBoot` makes is absent here. -/
example : ((bootSession stSpawnBase63x).map
    (fun s => (sessionSpawn s parentSpawn63x art23x 2 []).isSome))
    = some true := by decide

/-- (B2) Even the bound-1000 artifact spawns: the spawn entry
    never looks at the bound, however far over cap it is. -/
example : ((bootSession stSpawnBase63x).map
    (fun s => (sessionSpawn s parentSpawn63x art1000x 2 []).isSome))
    = some true := by decide

/-- (C) The spawned over-cap child runs to completion inside
    the cap-20 session: two round-robin ticks finish the parent
    (pid 1, its own 15 instructions) and then the child (pid 2),
    both at value 8. -/
example : ((bootSession stSpawnBase63x).map
    (fun s => (sessionSpawn s parentSpawn63x art23x 2 []).map
      (fun st => (runTicks 16 2 st).finished)))
    = some (some [(2, [.int 8]), (1, [.int 8])]) := by decide

example : ((bootSession stSpawnBase63x).map
    (fun s => (sessionSpawn s parentSpawn63x art23x 2 []).map
      (fun st => (runTicks 16 2 st).trapped)))
    = some (some []) := by decide
