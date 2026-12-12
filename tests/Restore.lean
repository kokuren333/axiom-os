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
