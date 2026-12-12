import AxiomProofs.GenRestart

/-! Lane 3 round 45 adversarial: finite-generation cycling, second
    restart, and pending-request authenticity (all executed with Lean
    4.36.0; base commit 564ae0a, verify exit 0, audit 6312).

    R45-1 (two-restart composition): the single-restart theorem
    `commit_after_rebuild` already covers two restarts by
    instantiation (the middle table has WF by `wf_ops` /
    `wf_restartG`). Pinned here as concrete `decide` checks plus the
    theorem instance. Attack FAILS: a gen-11 request made after the
    first restart does not revive after a second restart and a full
    grant cycle; a fresh request after the second restart gets gen 17
    and commits.

    R45-2 (NEW, executed demo of a design gap, no theorem broken):
    `checkRestoreGen` / `commitSend` accept any caller-built
    `SendReq` whose `gen` happens to be live. `SendReq` is a plain
    structure; nothing records that `mkReq` made it. Generations are
    small sequential numbers (the first grant is gen 0), so a
    snapshot-supplied request with a guessed generation passes the
    restore gate and its value lands in the queue. The theorems hold
    (`checkRestoreGen_sound` only promises the generation is live,
    not that `mkReq` made the request); the missing piece is an
    authenticity condition on pending requests in the snapshot.
    Fix direction: authenticate pending requests (e.g. a MAC over
    request + snapshot, or re-derive them from the kernel log
    instead of trusting the snapshot list), or state explicitly that
    snapshot requests are trusted / `mkReq`-made.

    R45-3 (executed facet of R27-4): the restore check only sees the
    `reqs` list it is handed. A live pending request omitted from
    that list passes restore (empty list) and still commits
    afterwards. The caller obligation to pass the complete pending
    set is still unproven and unwired.

    R45-4 (executed precision note on R31-1): `SafeRebuild` demands
    every key be non-live in the rebuilt table, which is stronger
    than the proof needs. A rebuild that keeps an unrelated key live
    is not a `SafeRebuild`, yet the revoked key's old request is
    still refused after a re-grant, and the unrelated key's request
    still commits. Conservatism, not unsoundness; a per-key rebuild
    condition would keep the liveness without weakening the refusal.
    -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.GenSend AxiomVM.Kernel.RestorePolicy

def cEmpty : GenTable := ⟨fun _ _ => none, fun _ _ => 0⟩
def cGrant : GenOp := .grant 1 (.send 0)
def cRevoke : GenOp := .revoke 1 (.send 0)
def cCyc5 : List GenOp :=
  [cGrant, cRevoke, cGrant, cRevoke, cGrant, cRevoke, cGrant, cRevoke, cGrant, cRevoke]
def cT5 : GenTable := applyOps cEmpty (cCyc5 ++ [cGrant])

def cS : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

def cR5 : SendReq := (mkReq cT5 1 0 (.nat 5)).getD ⟨0, 0, .nat 0, 0⟩
example : cR5.gen = 5 := by decide

-- R45-1: first restart, five cycles and a grant; the new request is gen 11.
def cT11 : GenTable :=
  applyOps (restartG (applyOps cT5 [cRevoke])) (cCyc5 ++ [cGrant])
def cR11 : SendReq := (mkReq cT11 1 0 (.nat 5)).getD ⟨0, 0, .nat 0, 0⟩
example : (mkReq cT11 1 0 (.nat 5)).map (·.gen) = some 11 := by decide
example : cT11.cur 1 (.send 0) = some 11 := by decide

-- Second restart, five cycles and a grant: gen 11 does not revive.
def cT17 : GenTable :=
  applyOps (restartG (applyOps cT11 [cRevoke])) (cCyc5 ++ [cGrant])
example : commitSend cT17 cS cR11 = none := by decide
-- A fresh request after the second restart gets gen 17 and commits.
example : (mkReq cT17 1 0 (.nat 5)).map (·.gen) = some 17 := by decide
example : ((mkReq cT17 1 0 (.nat 5)).bind (commitSend cT17 cS)).map (·.boxes)
    = some [(0, [.nat 5])] := by decide
-- The same refusal as an instance of the single-restart theorem.
example : commitSend cT17 cS cR11 = none :=
  commit_after_rebuild
    (wf_ops (wf_restartG (applyOps cT5 [cRevoke])) _)
    (by decide : mkReq cT11 1 0 (.nat 5) = some cR11) [cRevoke]
    (safe_restartG (applyOps cT11 [cRevoke])) (cCyc5 ++ [cGrant]) cS

-- R45-2: the first grant is gen 0; a request built by hand with that
-- generation, never made by `mkReq`, passes the restore gate and its
-- value (999, in wire range) lands in the queue.
def fT0 : GenTable := applyOps cEmpty [.grant 1 (.send 0)]
def fLegit : SendReq := (mkReq fT0 1 0 (.nat 5)).getD ⟨0, 0, .nat 0, 0⟩
example : (mkReq fT0 1 0 (.nat 5)).map (·.gen) = some 0 := by decide
def fForged : SendReq := ⟨1, 0, .nat 999, 0⟩
example : fForged ≠ fLegit := by decide
example : checkRestoreGen 1 2 cS (policyOf cS) fT0 cS [fForged] = true := by decide
example : (commitSend fT0 cS fForged).map (·.boxes) = some [(0, [.nat 999])] := by decide
-- The legitimate request with the same generation commits the same way;
-- the gate cannot tell the two apart.
example : (commitSend fT0 cS fLegit).map (·.boxes) = some [(0, [.nat 5])] := by decide

-- R45-3: restore with the pending request omitted from the list passes,
-- and the omitted live request still commits afterwards.
example : checkRestoreGen 1 2 cS (policyOf cS) fT0 cS [] = true := by decide
example : (commitSend fT0 cS fLegit).map (·.boxes) = some [(0, [.nat 5])] := by decide

-- R45-4: a rebuild that keeps the unrelated key (2, send 1) live is not
-- a `SafeRebuild`, yet the revoked key's old request stays refused and
-- the unrelated key still works.
def pT0 : GenTable := applyOps cEmpty [.grant 1 (.send 0), .grant 2 (.send 1)]
def pRA : SendReq := (mkReq pT0 1 0 (.nat 5)).getD ⟨0, 0, .nat 0, 0⟩
example : pRA.gen = 0 := by decide
def pTReb : GenTable :=
  ⟨fun p d => if p = 2 ∧ d = .send 1 then some 0 else none,
   (applyOps pT0 [cRevoke]).next⟩
example : ¬ SafeRebuild (applyOps pT0 [cRevoke]) pTReb := by
  intro h
  have h2 := h.1 2 (.send 1)
  simp [pTReb] at h2
example : pTReb.cur 2 (.send 1) = some 0 := by decide
example : commitSend (grantG pTReb 1 (.send 0)) cS pRA = none := by decide
example : (mkReq pTReb 2 1 (.nat 7)).map (·.gen) = some 0 := by decide
example : (commitSend pTReb cS ⟨2, 1, .nat 7, 0⟩).map (·.boxes)
    = some [(1, [.nat 7])] := by decide
