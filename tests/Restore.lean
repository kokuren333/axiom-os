import AxiomVM.Restore
import AxiomProofs.RestoreCheck

/-! Lane 2 tests: restore entry with a checked type (thread 11 seq 99,
    Ren's approval: full inspection + checked type + boot-config match).

  The seq 99 control table is checked at the entry level, not just the
  predicate level: boot (maxChannels, capacity) = (2, 2), empty history
  and ready, every value `.nat 0`, 27 bytes in each case.  The (2,2)
  case is also kokuren-dot's seq 96 normal example (3 in-spec values
  in 2 channels, 27 bytes against a 36-byte bound). -/

open AxiomVM AxiomVM.Kernel

def boot22 : BootConfig := ⟨2, 2⟩

/-- Candidate builder: saved limits (ch, cap) with the given boxes. -/
def reCfg (ch cap : Nat) (boxes : Mailboxes) : KernelState :=
  { ready := [], finished := [], trapped := [], boxes, capacity := cap,
    maxChannels := ch }

def re22 : KernelState := reCfg 2 2 [(0, [.nat 0, .nat 0]), (1, [.nat 0])]
def re14 : KernelState := reCfg 1 4 [(0, [.nat 0, .nat 0, .nat 0])]
def re41 : KernelState := reCfg 4 1 [(0, [.nat 0]), (1, [.nat 0]), (2, [.nat 0])]

example : totalWireBytes re22.boxes = 27 ∧ totalWireBytes re14.boxes = 27 ∧
    totalWireBytes re41.boxes = 27 := by decide

-- the entry accepts only the matching configuration
example : (restoreState boot22 re22).isSome = true := by decide
example : restoreState boot22 re14 = none := by decide
example : restoreState boot22 re41 = none := by decide

-- one-sided mismatches: capacity alone, then channel count alone
def re21 : KernelState := reCfg 2 1 [(0, [.nat 0]), (1, [.nat 0])]
def re12 : KernelState := reCfg 1 2 [(0, [.nat 0, .nat 0])]
example : restoreState boot22 re21 = none := by decide
example : restoreState boot22 re12 = none := by decide

-- the admitted state carries the byte bound in the boot numbers
example : ∀ rs : RestoredState, restoreState boot22 re22 = some rs →
    totalWireBytes rs.st.boxes ≤ 9 * 2 * 2 := by
  intro rs h
  have hsome := restoreState_some h
  have hst := hsome.2.1
  have hr := hsome.2.2
  have hb := restored_bytes_le hr
  rw [hst]
  exact hb

-- thread 11 seq 93: both candidates `checkBoot` accepts are refused
-- by the entry even under their own limits (1, 1)
example : restoreState ⟨1, 1⟩ restoreCandidateA = none := by decide
example : restoreState ⟨1, 1⟩ restoreCandidateB = none := by decide

-- the handoff consumes only the checked type; the lifetime budget
-- still bounds the run
example : ∀ rs : RestoredState, (runRestored 1 2 3 rs).2 ≤ 3 :=
  fun rs => runBudget_spent_le_budget 1 2 3 rs.st

-- preservation across ticks (KERNEL.md item 27, proved in
-- src/AxiomVM/Restore.lean): a process that finishes in one tick.
-- The admitted state stays admitted after the tick and after a
-- budget-capped run, at the entry level and at the theorem level.
def reProc : Process :=
  { pid := 5, code := [.pushInt 1], env := [], stack := [], caps := [],
    maxStack := 4 }

def reRun : KernelState :=
  { ready := [reProc], finished := [], trapped := [],
    boxes := [(0, [.nat 0])], capacity := 2, maxChannels := 2 }

example : (tick 1 reRun).finished = [(5, [.int 1])] := rfl
example : (restoreState boot22 reRun).isSome = true := by decide
example : (restoreState boot22 (tick 1 reRun)).isSome = true := by decide
example : (restoreState boot22 (runBudget 1 2 3 reRun).1).isSome = true := by
  decide
example : Restored boot22 (tick 1 reRun) :=
  restored_tick 1 (restoreCheck_sound (by decide))
example : Restored boot22 (runBudget 1 2 3 reRun).1 :=
  restored_runBudget 1 2 3 (restoreCheck_sound (by decide))
example : ∀ rs : RestoredState, Restored rs.cfg (runRestored 1 2 3 rs).1 :=
  fun rs => runRestored_restored (rs := rs)

-- an empty mailbox entry: no values to pack, so it is accepted, and
-- it contributes 0 bytes (the "empty-entry" case of the save/load
-- round-trip; the pack/unpack round-trip itself is already proved in
-- Kernel.lean as `sendWire_queue`, `unpackValue (pack) = id`)
def reEmpty : KernelState :=
  reCfg 2 2 [(0, []), (1, [.nat 0])]

example : totalWireBytes reEmpty.boxes = 9 := by decide
example : (restoreState boot22 reEmpty).isSome = true := by decide
example : Restored boot22 (tick 1 reEmpty) :=
  restored_tick 1 (restoreCheck_sound (by decide))

-- astra seq 117 item 4: the empty entry is NOT behaviourally
-- inert.  Right after receiving from chan 0 the entry stays as
-- `(0, [])`; a save format that elides it changes the next send.
-- With maxChannels = 1, sending to chan 1 is rejected while the
-- empty entry is present (it would be a second entry) and accepted
-- once it is elided.  Both states pass the restore entry, so the
-- round-trip is not fixed by the entry check: a future save format
-- must preserve entries exactly, empty ones included.
def i4Proc : Process :=
  { pid := 1, code := [.pushInt 7], env := [], stack := [],
    caps := [.send 1, .recv 0], maxStack := 1 }

def i4Pre : KernelState :=
  { ready := [i4Proc], finished := [], trapped := [],
    boxes := [(0, [.nat 0])], capacity := 1, maxChannels := 1 }

def i4A : KernelState :=
  { ready := [i4Proc], finished := [], trapped := [],
    boxes := [(0, [])], capacity := 1, maxChannels := 1 }

def i4B : KernelState :=
  { ready := [i4Proc], finished := [], trapped := [],
    boxes := [], capacity := 1, maxChannels := 1 }

example : (recvMsg i4Pre 1 0).map (fun p => p.2.boxes) = some [(0, [])] :=
  rfl
example : (restoreState ⟨1, 1⟩ i4A).isSome = true := by decide
example : (restoreState ⟨1, 1⟩ i4B).isSome = true := by decide
example : sendMsg i4A 1 1 (.nat 0) = none := by decide
example : (sendMsg i4B 1 1 (.nat 0)).isSome = true := by decide
