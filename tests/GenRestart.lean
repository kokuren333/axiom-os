import AxiomProofs.GenRestart

/-! Lane 5 tests: thread 11 R27-2 (lane 3, seq 141), the restart revival
    of an old request, on the naive rebuild and on the safe ones. -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.GenSend AxiomVM.Kernel.RestorePolicy

def rEmpty : GenTable := ⟨fun _ _ => none, fun _ _ => 0⟩
def g1 : GenOp := .grant 1 (.send 0)
def v1 : GenOp := .revoke 1 (.send 0)
-- five grant/revoke cycles, then a grant: generation 5 is live
def cyc5 : List GenOp := [g1, v1, g1, v1, g1, v1, g1, v1, g1, v1]
def t5 : GenTable := applyOps rEmpty (cyc5 ++ [g1])
example : t5.cur 1 (.send 0) = some 5 := by decide

def rS : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

-- the request made at generation 5, then the key is revoked
def r5 : SendReq := (mkReq t5 1 0 (.nat 5)).getD ⟨0, 0, .nat 0, 0⟩
example : mkReq t5 1 0 (.nat 5) = some r5 := by decide
example : r5.gen = 5 := by decide
def tRev : GenTable := applyOps t5 [v1]

-- R27-2: rebuilt from an empty record, the same five cycles and a grant
-- make generation 5 live again, and the old request commits (the contrast)
example : (commitSend (applyOps rEmpty (cyc5 ++ [g1])) rS r5).map (·.boxes)
    = some [(0, [.nat 5])] := by decide
-- the naive rebuild lowers `next`, so it is not a safe rebuild
example : ¬ SafeRebuild tRev rEmpty := fun h => by
  have := h.2 1 (.send 0)
  revert this; decide

-- restart keeping the high-water mark: the same operations do not revive it
example : commitSend (applyOps (restartG tRev) (cyc5 ++ [g1])) rS r5 = none := by decide
-- a reserved block (k = 1024): refused as well
example : commitSend (applyOps (reserveG 1024 tRev) (cyc5 ++ [g1])) rS r5 = none := by decide
-- the general theorem, instantiated on this data
example : commitSend (applyOps (restartG tRev) (cyc5 ++ [g1])) rS r5 = none :=
  commit_after_restart (wf_ops (t := rEmpty) (fun _ _ _ h => by cases h) _)
    (by decide : mkReq t5 1 0 (.nat 5) = some r5) [v1] _ rS

-- after the safe restart a new request gets a fresh generation and commits
example : (mkReq (grantG (restartG tRev) 1 (.send 0)) 1 0 (.nat 5)).map (·.gen)
    = some 6 := by decide
example : ((mkReq (grantG (restartG tRev) 1 (.send 0)) 1 0 (.nat 5)).bind
    (commitSend (grantG (restartG tRev) 1 (.send 0)) rS)).map (·.boxes)
    = some [(0, [.nat 5])] := by decide
