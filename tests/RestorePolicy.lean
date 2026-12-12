import AxiomProofs.RestorePolicy
import AxiomProofs.RestoreLimits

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

-- seq 117: exact matching of the audited capabilities refuses the legitimate T
example : capsExact rpS rpT = false := by decide
example : capsExact rpS rpS = true := by decide

-- astra seq 124: audited start = stA21 with maxCaps := 1 (all seven boot values fixed),
-- candidates differ only in pid 1's capabilities ([] or [.send 0])
open AxiomVM.Kernel.RestoreLimits in
section
def r24Ref : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [], maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }
def r24Gain : KernelState :=
  { r24Ref with ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [],
                            caps := [.send 0], maxStack := 1 }] }
-- limits and provenance both accept the gained capability, and it is usable:
-- the two checks together do not fix where the send right came from
example : RestoreLimits.checkRestoreLimits (RestoreLimits.limitsOf r24Ref) r24Gain = true := by
  decide
example : checkRestoreFrom 1 1 r24Ref r24Gain = true := by decide
example : (dispatch r24Gain (.sendWire 1 0 (.nat 0))).isSome = true := by decide
-- the policy check refuses it; the unchanged candidate passes all three
example : checkRestorePolicy 1 1 r24Ref (policyOf r24Ref) r24Gain = false := by decide
example : RestoreLimits.checkRestoreLimits (RestoreLimits.limitsOf r24Ref) r24Ref = true := by
  decide
example : checkRestorePolicy 1 1 r24Ref (policyOf r24Ref) r24Ref = true := by decide
end

-- re-grant control: pid 2 holds .send 0 with its delegation bit and grants it back to pid 1
def rgS : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [],
                caps := [.send 0, .delegate (.send 0)], maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 1,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 2 }
def rgT : KernelState := revokeHeldCap rgS 1 (.send 0)
def rgR : KernelState := (dispatch rgT (.grant 2 1 (.send 0))).getD rgT
def rgPolT : CapPolicy := revokePolicy (policyOf rgS) 1 (.send 0)
def rgPolR : CapPolicy := grantPolicy rgPolT 1 (.send 0)
example : (dispatch rgT (.grant 2 1 (.send 0))).isSome = true := by decide
-- after the revocation: T accepted, the old S refused
example : checkRestorePolicy 1 1 rgS rgPolT rgT = true := by decide
example : checkRestorePolicy 1 1 rgS rgPolT rgS = false := by decide
-- after the legitimate re-grant: R accepted and can send (not refused by mistake)
example : checkRestorePolicy 1 1 rgS rgPolR rgR = true := by decide
example : (dispatch rgR (.sendWire 1 0 (.nat 0))).isSome = true := by decide
-- R's capabilities equal S's, so the old S passes again under the re-granted policy:
-- the policy check judges the right in force, not the history of the snapshot
example : rgR.ready = rgS.ready := by decide
example : checkRestorePolicy 1 1 rgS rgPolR rgS = true := by decide
-- exact matching accepts R only because the re-grant restored the audited list
example : capsExact rgS rgT = false := by decide
example : capsExact rgS rgR = true := by decide
