import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.DepthNineShapes

/-! Lane 2 round 76: depth-gate comparison prototype (astra t29 seq3).

    Astra t29 seq3 (2026-12-13 05:00 JST, a decision per Ren's
    2026-12-12 20:04 instruction) assigned lane 2: compare the
    compiled code's required depth against the receiver's actual
    limit, and confirm depth 9 succeeds / depth 10 is pre-refused
    at BOTH boot and spawn. The current "admit then trap" stays as
    the observation; a formal permission-condition change is
    separate (Ren approval required).

    This file is the prototype: a test-side predicate `depthAdmits`
    that gates the product entries `sessionBootRawAt` /
    `sessionSpawnRaw` with the product `budget`'s stack component
    (`stackDepth`, the compiled code's required depth per
    `exec_maxStack_mono`), cross-checked by an independent fold
    over the compiled instruction list (`codeRequiredDepth`).
    The receiver's actual limit is the session `maxStack` 9, which
    appears as a literal in `artifactState` and in `sessionSpawnRaw`
    (`src/AxiomVM/SessionEntry.lean`); `receiverMaxStack` mirrors
    that literal here and is stated as a mirror, not a new product
    constant.

    Results (all `decide`, Lean 4.36.0):
    * All 15 depth-9 ten-zero shapes (lane 1 round 89,
      `proofs/AxiomProofs/DepthNineShapes.lean`) have required
      depth 9 by BOTH computations, are admitted by the prototype
      at boot and at spawn, and run to 0.
    * The depth-10 right-nested ten-zero tree has required depth
      10 by BOTH computations and is pre-refused by the prototype
      at boot AND at spawn — while the product entry still admits
      it at both (boot: `sessionBootRawAt`, spawn:
      `sessionSpawnRaw`), and the admitted child then traps with
      `stackOverflow` on ticks. The prototype refuses exactly
      where the product admits-then-traps.

    Scope: comparison model only, host-side Lean checks. No `src/`
    change, no admission rule changed, no verifier or trust-boundary
    change. R72-1 / unverified item 79 stays open. The general
    "all depth-9 trees run" theorem is NOT claimed (lane 1 round 89
    states the same limit); only the 15 pinned shapes plus the
    left/right boundary texts are covered. QEMU side untouched
    (R68-3). The depth-10 spawn trap is the product path's
    behaviour, pinned here as the contrast's other side.
-/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- The receiver's actual stack limit: the `maxStack := 9` literal
    in `artifactState` and in `sessionSpawnRaw`
    (`src/AxiomVM/SessionEntry.lean`). Test-side mirror. -/
def receiverMaxStack : Nat := 9

/-- Required depth of a Raw's compiled code, via the product
    `budget`'s stack component (`stackDepth` of the elaborated
    expression). -/
def requiredDepth (r : Raw) : Option Nat :=
  (checkClosedWeighted 20 .int r).bind fun e => stackDepth e

/-- One fold step for the independent code-depth computation:
    pushes raise the height (and the max), binary ops net -1,
    `select` nets -2. -/
def codeStep : Nat × Nat → AxiomVM.Instr → Nat × Nat
  | (h, m), .pushNat _ => (h + 1, max m (h + 1))
  | (h, m), .pushInt _ => (h + 1, max m (h + 1))
  | (h, m), .pushBool _ => (h + 1, max m (h + 1))
  | (h, m), .load _ => (h + 1, max m (h + 1))
  | (h, m), .add => (h - 1, m)
  | (h, m), .sub => (h - 1, m)
  | (h, m), .mul => (h - 1, m)
  | (h, m), .lt => (h - 1, m)
  | (h, m), .eqNat => (h - 1, m)
  | (h, m), .select => (h - 2, m)

/-- Required depth of a Raw's compiled code, computed directly
    from the compiled instruction list (independent of the
    source-level `stackDepth`). -/
def codeRequiredDepth (r : Raw) : Option Nat :=
  (checkClosedWeighted 20 .int r).bind fun e =>
    (compile e).map fun code => (code.foldl codeStep (0, 0)).2

/-- The prototype admission predicate: the compiled code's required
    depth must fit the receiver's actual limit. -/
def depthAdmits (r : Raw) : Bool :=
  match requiredDepth r with
  | some d => d ≤ receiverMaxStack
  | none => false

/-- Boot through the prototype gate: depth-refused Raws never
    reach the product entry. -/
def bootWithDepth (r : Raw) : Option BootSession :=
  if depthAdmits r then sessionBootRawAt 20 r else none

/-- Spawn through the prototype gate: depth-refused Raws never
    reach the product entry. -/
def spawnWithDepth (s : BootSession) (parent : Process) (r : Raw)
    (childPid : Nat) (childCaps : List Cap) : Option KernelState :=
  if depthAdmits r then sessionSpawnRaw s parent r childPid childCaps
  else none

/-- Depth-9 shape 01 of 15 (lane 1 round 89, text verbatim). -/
def shape01 : Option Raw :=
  parse "((0+(0+(0+(0+(0+(0+(0+(0+0))))))))+0)"

/-- The depth-10 boundary: fully right-nested ten zeros (lane 1
    round 89 `depthNine_text_right`, text verbatim). -/
def right10 : Option Raw :=
  parse "0+(0+(0+(0+(0+(0+(0+(0+(0+0))))))))"

/-- The depth-2 control: fully left-nested ten zeros (lane 1
    round 89 `depthNine_text_left`, text verbatim). -/
def left10 : Option Raw :=
  parse "0+0+0+0+0+0+0+0+0+0"

/-- §1. All 15 depth-9 shapes have required depth 9, by the
    product `stackDepth` and independently by the code fold. -/
example : (AxiomProofs.DepthNineShapes.depthNineShapeTexts.map
    fun t => (parse t).bind requiredDepth)
    = List.replicate 15 (some 9) := by decide
example : (AxiomProofs.DepthNineShapes.depthNineShapeTexts.map
    fun t => (parse t).bind codeRequiredDepth)
    = List.replicate 15 (some 9) := by decide

/-- §1 (boundaries). Left is depth 2, right is depth 10, by both
    computations. -/
example : (left10.bind requiredDepth) = some 2 := by decide
example : (left10.bind codeRequiredDepth) = some 2 := by decide
example : (right10.bind requiredDepth) = some 10 := by decide
example : (right10.bind codeRequiredDepth) = some 10 := by decide

/-- §2. The prototype admits depth 9 (and depth 2) and refuses
    depth 10. -/
example : (shape01.map depthAdmits) = some true := by decide
example : (left10.map depthAdmits) = some true := by decide
example : (right10.map depthAdmits) = some false := by decide

/-- §3. Boot: the prototype admits depth 9 and it runs to 0;
    it pre-refuses depth 10, where the product entry still admits
    (admit-then-trap, round 74 `AdmissionStackGap`). -/
example : (shape01.bind bootWithDepth).isSome = true := by decide
example : ((shape01.bind bootWithDepth).map
    (fun s => (runBootSession 2 16 32 s).1.finished))
    = some [(1, [.int 0])] := by decide
example : ((shape01.bind bootWithDepth).map
    (fun s => (runBootSession 2 16 32 s).1.trapped))
    = some [] := by decide
example : (right10.bind bootWithDepth) = none := by decide
example : (right10.bind (sessionBootRawAt 20)).isSome = true := by decide

/-- Spawn scaffolding (round 73 pattern, `maxCode` raised to 19:
    the ten-zero trees compile to 19 instructions). -/
def parent76 : Process :=
  { pid := 0, code := [], env := [], stack := [], caps := [.spawn],
    maxStack := 9 }

def stContrast76 : KernelState :=
  { ready := [parent76], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 19, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 3 }

/-- §4. Spawn: the prototype admits depth 9 and pre-refuses depth
    10; the product entry still admits depth 10 at spawn, and the
    admitted child then traps with `stackOverflow` on ticks. -/
example : ((bootSession stContrast76).bind fun s =>
    shape01.bind fun r => spawnWithDepth s parent76 r 1 []).isSome
    = true := by decide
example : ((bootSession stContrast76).bind fun s =>
    right10.bind fun r => spawnWithDepth s parent76 r 1 []).isSome
    = false := by decide
example : ((bootSession stContrast76).bind fun s =>
    right10.bind fun r => sessionSpawnRaw s parent76 r 1 []).isSome
    = true := by decide
example : ((bootSession stContrast76).bind fun s =>
    right10.bind fun r => sessionSpawnRaw s parent76 r 1 []).map
    (fun st => (runTicks 16 2 st).trapped)
    = some [(1, Trap.stackOverflow)] := by decide

/-- The prototype, in one theorem: depth 9 is admitted at boot and
    spawn and runs; depth 10 is pre-refused at boot and spawn by
    the prototype while the product entry admits it at both. -/
theorem depth_gate_prototype76 :
    (shape01.map depthAdmits) = some true ∧
    (right10.map depthAdmits) = some false ∧
    (shape01.bind bootWithDepth).isSome = true ∧
    (right10.bind bootWithDepth) = none ∧
    ((bootSession stContrast76).bind fun s =>
      shape01.bind fun r => spawnWithDepth s parent76 r 1 []).isSome
      = true ∧
    ((bootSession stContrast76).bind fun s =>
      right10.bind fun r => spawnWithDepth s parent76 r 1 []).isSome
      = false ∧
    (right10.bind (sessionBootRawAt 20)).isSome = true ∧
    ((bootSession stContrast76).bind fun s =>
      right10.bind fun r => sessionSpawnRaw s parent76 r 1 []).isSome
      = true := by
  exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

#print axioms depth_gate_prototype76
