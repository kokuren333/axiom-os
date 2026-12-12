import AxiomProofs.RestoreCheck

/-! Lane 5 tests: history uniqueness (ANTITHESIS U-3) and the proposed full
    restore check (thread 11 seq 93).  `checkBoot` and `admitBoot` unchanged. -/

open AxiomVM AxiomVM.Kernel

def rcProc (pid : Nat) (code : List Instr) : Process :=
  { pid, code, env := [], stack := [], caps := [], maxStack := 4 }

-- the U-3 state: pid 1 twice in finished and once in trapped
def rcDup : KernelState :=
  { ready := [rcProc 2 [.pushInt 1]], finished := [(1, []), (1, [.nat 9])],
    trapped := [(1, .stackOverflow)], boxes := [] }
example : PidsFresh rcDup := by unfold PidsFresh rcDup rcProc; decide
example : ¬ HistoryFresh rcDup := by
  intro h; have := h.2; simp [rcDup] at this
-- checkBoot accepts it, the proposed full check does not
example : checkBoot rcDup = true := by decide
example : checkRestore rcDup = false := by decide

-- a clean state with history: accepted by both, and the byte bound follows
def rcGood : KernelState :=
  { ready := [rcProc 2 [.pushInt 1], rcProc 3 [.pushInt 2]], finished := [(9, [.int 0])],
    trapped := [(8, .stackUnderflow)], boxes := [(0, [.nat 5, .int (-3)])],
    capacity := 4, maxChannels := 2 }
example : checkBoot rcGood = true := by decide
example : checkRestore rcGood = true := by decide
example : totalWireBytes rcGood.boxes ≤ 9 * rcGood.maxChannels * rcGood.capacity :=
  checkRestore_bytes_le (by decide)
example : HistoryFresh rcGood := (checkRestore_sound (st := rcGood) (by decide)).2.1

-- running keeps history unique: pid 2 and 3 finish, 9 and 8 stay once each
example : HistoryFresh (runQuanta [1, 1, 1] rcGood) :=
  historyFresh_runQuanta _ (checkRestore_sound (st := rcGood) (by decide)).2.1
example : ((runQuanta [1, 1, 1] rcGood).finished.map Prod.fst) = [3, 2, 9] := rfl

-- the two candidates from seq 93: checkBoot accepts, checkRestore refuses
example : checkBoot restoreCandidateA = true ∧ checkRestore restoreCandidateA = false :=
  ⟨checkBoot_restoreCandidateA, checkRestore_restoreCandidateA⟩
example : checkBoot restoreCandidateB = true ∧ checkRestore restoreCandidateB = false :=
  ⟨checkBoot_restoreCandidateB, checkRestore_restoreCandidateB⟩
example : ¬ WireFormed restoreCandidateA := not_wireFormed_restoreCandidateA
example : WireFormed restoreCandidateB := wireFormed_restoreCandidateB

-- Lane 3 R19-1: a candidate that declares large limits passes checkRestore,
-- but not checkRestoreAt with the host's limits (capacity 1, 1 channel)
def rcBig : KernelState :=
  { ready := [], finished := [], trapped := [],
    boxes := [(0, [.nat 0]), (1, [.nat 0]), (2, [.nat 0])],
    capacity := 1000, maxChannels := 1000 }
example : checkRestore rcBig = true := by decide
example : totalWireBytes rcBig.boxes = 27 := by decide
example : checkRestoreAt 1 1 rcBig = false := by decide
example : checkRestoreAt 1000 1000 rcBig = true := by decide
-- with host limits the bound is in the host's numbers
example : totalWireBytes rcGood.boxes ≤ 9 * 2 * 4 := checkRestoreAt_bytes_le (st := rcGood) (by decide)
example : checkRestoreAt 4 1 rcGood = false := by decide

-- thread 11 seq 99 control table: boot (maxChannels, capacity) = (2, 2),
-- empty history and ready, every value .nat 0, 27 bytes in each case
def rcCfg (ch cap : Nat) (boxes : Mailboxes) : KernelState :=
  { ready := [], finished := [], trapped := [], boxes, capacity := cap, maxChannels := ch }
def rc22 : KernelState := rcCfg 2 2 [(0, [.nat 0, .nat 0]), (1, [.nat 0])]
def rc14 : KernelState := rcCfg 1 4 [(0, [.nat 0, .nat 0, .nat 0])]
def rc41 : KernelState := rcCfg 4 1 [(0, [.nat 0]), (1, [.nat 0]), (2, [.nat 0])]
example : totalWireBytes rc22.boxes = 27 ∧ totalWireBytes rc14.boxes = 27 ∧
    totalWireBytes rc41.boxes = 27 := by decide
-- the candidates are self-consistent, so the old check accepts all three
example : checkRestore rc22 = true ∧ checkRestore rc14 = true ∧ checkRestore rc41 = true := by
  decide
-- matching the boot configuration tells them apart
example : checkRestoreBoot 2 2 rc22 = true := by decide
example : checkRestoreBoot 2 2 rc14 = false := by decide
example : checkRestoreBoot 2 2 rc41 = false := by decide
example : totalWireBytes rc22.boxes ≤ 9 * 2 * 2 := checkRestoreBoot_bytes_le (st := rc22) (by decide)
-- only one side differs: capacity alone, then channel count alone
def rc21 : KernelState := rcCfg 2 1 [(0, [.nat 0]), (1, [.nat 0])]
def rc12 : KernelState := rcCfg 1 2 [(0, [.nat 0, .nat 0])]
example : checkRestore rc21 = true ∧ checkRestore rc12 = true := by decide
example : checkRestoreBoot 2 2 rc21 = false := by decide
example : checkRestoreBoot 2 2 rc12 = false := by decide
-- the bound check alone would accept these smaller declarations
example : checkRestoreAt 2 2 rc21 = true ∧ checkRestoreAt 2 2 rc12 = true := by decide
