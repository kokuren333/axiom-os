import AxiomProofs.RestorePolicy

/-! Lane 5 tests: astra seq 117's three rows and lane 3 R22-2, with the
    current capability policy as a separate input. -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.RestorePolicy AxiomVM.Kernel.ResumeProvenance

-- astra seq 117: boot and snapshot capacity = maxChannels = 1, pid 1 only,
-- code [pushInt 7], maxStack 1, caps [.send 0]
def rpS : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }
def rpT : KernelState := revokeHeldCap rpS 1 (.send 0)

def polBefore : CapPolicy := policyOf rpS
def polAfter : CapPolicy := revokePolicy polBefore 1 (.send 0)

-- the provenance check alone gives the same answer on all three rows (seq 117 table)
example : checkRestoreFrom 1 1 rpS rpS = true := by decide
example : checkRestoreFrom 1 1 rpS rpT = true := by decide
-- row 1: policy before the revocation, candidate S: accepted, the send succeeds
example : checkRestorePolicy 1 1 rpS polBefore rpS = true := by decide
example : (dispatch rpS (.sendWire 1 0 (.nat 0))).isSome = true := by decide
-- row 2: policy after the revocation, candidate T: accepted, the send is refused
example : checkRestorePolicy 1 1 rpS polAfter rpT = true := by decide
example : (dispatch rpT (.sendWire 1 0 (.nat 0))).isSome = false := by decide
-- row 3: policy after the revocation, candidate S (rollback): refused
example : checkRestorePolicy 1 1 rpS polAfter rpS = false := by decide
-- row 2 in general: revoking in both keeps the check
example : capsWithin polAfter rpT = true := capsWithin_revoke (by decide)

-- lane 3 R22-2: a state that gained .send 0 over the audited start
def rpA : KernelState :=
  { rpS with ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [],
                         maxStack := 1 }] }
def rpGain : KernelState :=
  { rpS with ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [],
                         caps := [.send 0], maxStack := 1 }] }
example : checkRestoreFrom 1 1 rpA rpGain = true := by decide
example : checkRestorePolicy 1 1 rpA (policyOf rpA) rpGain = false := by decide
example : checkRestorePolicy 1 1 rpA (policyOf rpA) rpA = true := by decide

-- R22-3 stays open: a forged queued message passes this check too
example : checkRestorePolicy 1 1 rpA (policyOf rpA) { rpA with boxes := [(0, [.nat 99])] }
    = true := by decide
