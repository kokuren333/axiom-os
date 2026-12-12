import AxiomProofs.GenSend

/-! Lane 5 tests: thread 11 seq 129 (post 240) table, same destination,
    every other send condition holding.  The generation record is kept
    outside the snapshot; the kernel state carries the matching caps. -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.GenSend AxiomVM.Kernel.RestorePolicy

def gEmpty : GenTable := ⟨fun _ _ => none, fun _ _ => 0⟩
-- pid 1 may send on channel 0; pid 2's send on channel 1 is the unrelated capability
def gT0 : GenTable := applyOps gEmpty [.grant 1 (.send 0), .grant 2 (.send 1)]

def gS : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

-- the request pid 1 made before anything changed
def gReq : SendReq := (mkReq gT0 1 0 (.nat 5)).getD ⟨0, 0, .nat 0, 0⟩
example : mkReq gT0 1 0 (.nat 5) = some gReq := by decide
example : gReq.gen = 0 := by decide

def revoke1 : GenOp := .revoke 1 (.send 0)
def regrant1 : GenOp := .grant 1 (.send 0)
-- the kernel state after revoke (T) and after revoke→re-grant (R = S's caps again)
def gT : KernelState := revokeHeldCap gS 1 (.send 0)
def gR : KernelState := { gT with ready := addCap gT.ready 1 (.send 0) }
example : gR.ready = gS.ready := by decide

-- row 1: restored unchanged and committed: allowed, the message is queued
example : checkRestoreGen 1 2 gS (policyOf gS) gT0 gS [gReq] = true := by decide
example : (commitSend gT0 gS gReq).map (·.boxes) = some [(0, [.nat 5])] := by decide

-- row 2: restored, then revoked before commit: refused, queue unchanged
example : (commitStep (applyOps gT0 [revoke1]) gT gReq).2 = false := by decide
example : (commitStep (applyOps gT0 [revoke1]) gT gReq).1.boxes = gT.boxes := by decide

-- row 3: revoke→re-grant, then the pre-revocation request is restored: refused
example : checkRestoreGen 1 2 gS (policyOf gS) (applyOps gT0 [revoke1, regrant1]) gS [gReq]
    = false := by decide
-- while the capability check alone still lets the old S through (seq 126 contrast kept)
example : checkRestorePolicy 1 2 gS
    (grantPolicy (revokePolicy (policyOf gS) 1 (.send 0)) 1 (.send 0)) gS = true := by decide

-- row 4: restored, then revoke→re-grant before commit: refused, queue unchanged
example : (commitStep (applyOps gT0 [revoke1, regrant1]) gR gReq).2 = false := by decide
example : (commitStep (applyOps gT0 [revoke1, regrant1]) gR gReq).1.boxes = gR.boxes := by
  decide

-- row 5: after the re-grant, the same content made anew: allowed (fresh generation 1)
example : (mkReq (applyOps gT0 [revoke1, regrant1]) 1 0 (.nat 5)).map (·.gen) = some 1 := by
  decide
example : ((mkReq (applyOps gT0 [revoke1, regrant1]) 1 0 (.nat 5)).bind
    (commitSend (applyOps gT0 [revoke1, regrant1]) gR)).map (·.boxes)
    = some [(0, [.nat 5])] := by decide

-- row 6: only the unrelated capability revoked: allowed
example : (commitSend (applyOps gT0 [.revoke 2 (.send 1)]) (revokeHeldCap gS 2 (.send 1))
    gReq).map (·.boxes) = some [(0, [.nat 5])] := by decide

-- the legitimate T with no pending request is not refused by the restore check
example : checkRestoreGen 1 2 gS (revokePolicy (policyOf gS) 1 (.send 0))
    (applyOps gT0 [revoke1]) gT [] = true := by decide

-- success keeps the existing conditions: a full queue refuses a live request
def gFull : KernelState := { gS with boxes := [(0, [.nat 1])] }
example : commitSend gT0 gFull gReq = none := by decide

-- the general statements behind rows 2–4 and 6
example (st : KernelState) :
    commitSend (applyOps gT0 ([] ++ GenOp.revoke 1 (.send 0) :: [regrant1, revoke1, regrant1]))
      st gReq = none :=
  commit_after_revoke (t := gT0) (wf_ops (fun _ _ _ h => by simp [gEmpty] at h) _)
    (by decide : mkReq gT0 1 0 (.nat 5) = some gReq) _ _ st
