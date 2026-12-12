import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Encoding
import AxiomLang.Entry

/-! Lane 2 round 86: the entry's type gate is a *fixed expected
    type*, not a weight-only filter (R80-3 follow-up).

    Round 85 pinned the observation: the `.lt` tail program is
    the compiler output of the well-typed bool Raw `(1+1)<1`,
    yet the product entry `sessionBootRawAt` refuses it because
    it fixes the expected type to `.int`
    (`src/AxiomVM/SessionEntry.lean:186`). The bare program runs
    to `.bool false`. This file pins the other side of that
    contrast with tests-side copies of the entry that fix the
    expected type to `.bool` instead:

    * A `.bool`-fixing entry admits `(1+1)<1` at cap 20 and runs
      it to `.bool false` — the refusal is the fixed expected
      type, not the program, its weight, or its well-typedness.
    * The same `.bool` entry refuses the int Raw `(1+1)-1`:
      the gate is symmetric — it admits exactly the fixed
      expected type, nothing else.
    * The product spawn entry `sessionSpawnRaw` fixes `.int`
      too (`src/AxiomVM/SessionEntry.lean:252`), so the bool
      child is refused at spawn as well as at boot; a
      tests-side `.bool` spawn variant admits it with the
      expected compiled code.

    Scope: host-side Lean checks only. Comparison model only;
    no `src/` change, no verifier or trust-boundary change, no
    design decision taken here — whether the product entry
    *should* admit bool programs stays open (unverified item
    95, R80-3) for astra / Ren. No `sorry` / `admit`.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-! ## §0. The Raws and the tests-side bool entry -/

/-- `(1+1)<1`: the Raw behind the `.lt` tail program (verbatim
    from round 85's `rawLt85`). -/
def rawLt86 : Raw :=
  .lt (.add (.litInt 1) (.litInt 1)) (.litInt 1)

/-- `(1+1)-1`: the int Raw behind the `.sub` tail program
    (verbatim from round 85's `rawSub85`). -/
def rawSub86 : Raw :=
  .sub (.add (.litInt 1) (.litInt 1)) (.litInt 1)

/-- The `.lt` tail program: prefix after 4 instructions plus
    `.lt` (verbatim from round 85's `prefixP4A85 ++ [.lt]`). -/
def codeLt86 : List Instr :=
  [.pushInt 1, .pushInt 1, .add, .pushInt 1, .lt]

/-- Tests-side copy of `sessionBootRawAt` with the expected type
    fixed to `.bool` instead of `.int`. Verbatim copy of the
    product definition apart from the one type argument. -/
def sessionBootRawAtBool (cap : Nat) (raw : Raw) : Option BootSession :=
  (checkClosedWeighted cap .bool raw).bind fun e =>
    (compile e).bind fun code =>
      bootSession (artifactState code)

/-- Tests-side copy of `sessionRunRaw` through the bool entry. -/
def sessionRunRawBoolAt (cap quantum ticks budget : Nat) (raw : Raw) :
    Option (KernelState × Nat) :=
  (sessionBootRawAtBool cap raw).map (runBootSession quantum ticks budget)

/-- Tests-side copy of `sessionSpawnRaw` with the expected type
    fixed to `.bool` instead of `.int`. Verbatim copy of the
    product definition apart from the one type argument. -/
def sessionSpawnRawBool (s : BootSession) (parent : Process) (raw : Raw)
    (childPid : Nat) (childCaps : List Cap) : Option KernelState :=
  (checkClosedWeighted sessionCap .bool raw).bind fun e =>
    (compile e).bind fun code =>
      spawn parent
        { pid := childPid, code := code, env := [], stack := [],
          caps := childCaps, maxStack := 9 }
        s.rs.st

/-! ## §1. Boot: the bool entry admits the bool Raw, refuses the int Raw -/

/-- The bool entry admits `(1+1)<1` at cap 20 and runs it to
    `.bool false`. -/
theorem bool_entry_admits_lt :
    (sessionBootRawAtBool 20 rawLt86).isSome = true ∧
    ((sessionRunRawBoolAt 20 2 16 16 rawLt86).map (fun p => p.1.finished))
      = some [(1, [.bool false])] := by
  exact ⟨by decide, by decide⟩

/-- The bool entry refuses the int Raw `(1+1)-1`: the checker
    itself returns `none` at `.bool`. -/
theorem bool_entry_refuses_int :
    sessionBootRawAtBool 20 rawSub86 = none ∧
    checkClosedWeighted 20 .bool rawSub86 = none := by
  exact ⟨by decide, by decide⟩

/-- Contrast with the product entry (re-pin of round 85):
    it refuses the bool Raw and admits the int Raw — the two
    entries differ only in the fixed expected type. -/
theorem product_entry_contrast86 :
    sessionBootRawAt 20 rawLt86 = none ∧
    (sessionBootRawAt 20 rawSub86).isSome = true ∧
    (checkClosedWeighted 20 .bool rawLt86).bind compile
      = some codeLt86 := by
  exact ⟨by decide, by decide, by decide⟩

/-! ## §2. Spawn: the type gate applies at spawn too -/

/-- Parent process in the session state: holds `spawn`, the
    first-level delegate `delegate (send 0)`, and the second-level
    delegate the #91 rule requires (verbatim from
    `tests/SessionEntryRaw.lean`'s `parentSpawn`). -/
def parentSpawn86 : Process :=
  { pid := 1, code := [.pushInt 1], env := [], stack := [],
    caps := [Cap.spawn, Cap.delegate (Cap.send 0),
             Cap.delegate (Cap.delegate (Cap.send 0))],
    maxStack := 9 }

/-- Session base state for the spawn pins (verbatim from
    `tests/SessionEntryRaw.lean`'s `stSpawnBase`). -/
def stSpawnBase86 : KernelState :=
  { ready := [parentSpawn86], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 15, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 3 }

/-- The product spawn entry refuses the bool child (it fixes
    `.int`), admits the int child, and the tests-side bool
    spawn variant admits the bool child with the expected
    compiled code. -/
theorem spawn_bool_contrast86 :
    ((bootSession stSpawnBase86).map
      (fun s => (sessionSpawnRaw s parentSpawn86 rawLt86 2
        [Cap.delegate (Cap.send 0)]).isSome))
      = some false ∧
    ((bootSession stSpawnBase86).map
      (fun s => (sessionSpawnRaw s parentSpawn86 rawSub86 2
        [Cap.delegate (Cap.send 0)]).isSome))
      = some true ∧
    ((bootSession stSpawnBase86).map
      (fun s => (sessionSpawnRawBool s parentSpawn86 rawLt86 2
        [Cap.delegate (Cap.send 0)]).isSome))
      = some true ∧
    ((bootSession stSpawnBase86).bind
      (fun s => sessionSpawnRawBool s parentSpawn86 rawLt86 2
        [Cap.delegate (Cap.send 0)])).map
      (fun st => (st.ready.find? (fun p => p.pid = 2)).map (fun p => p.code))
      = some (some codeLt86) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-! ## §3. Summary -/

/-- Summary: the entry's type gate is the fixed expected type,
    at boot and at spawn. -/
theorem boolEntryContrast86 :
    ((sessionBootRawAtBool 20 rawLt86).isSome = true ∧
    ((sessionRunRawBoolAt 20 2 16 16 rawLt86).map (fun p => p.1.finished))
      = some [(1, [.bool false])]) ∧
    (sessionBootRawAtBool 20 rawSub86 = none) ∧
    (sessionBootRawAt 20 rawLt86 = none ∧
    (sessionBootRawAt 20 rawSub86).isSome = true) ∧
    (((bootSession stSpawnBase86).map
      (fun s => (sessionSpawnRaw s parentSpawn86 rawLt86 2
        [Cap.delegate (Cap.send 0)]).isSome))
      = some false ∧
    ((bootSession stSpawnBase86).map
      (fun s => (sessionSpawnRawBool s parentSpawn86 rawLt86 2
        [Cap.delegate (Cap.send 0)]).isSome))
      = some true) :=
  ⟨bool_entry_admits_lt, bool_entry_refuses_int.1,
    ⟨product_entry_contrast86.1, product_entry_contrast86.2.1⟩,
    ⟨spawn_bool_contrast86.1, spawn_bool_contrast86.2.2.1⟩⟩

#print axioms boolEntryContrast86
