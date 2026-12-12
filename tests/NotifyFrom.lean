import AxiomProofs.NotifyFrom

/-! Lane 5 tests: lane 3 round 20, R20-3.  With the first turn fixed,
    a session that starts late reports the skipped prefix as a gap
    instead of accepting it and leaving turns 0–4 stale forever. -/

open AxiomProofs.NotifyDedup

-- R20-3's run with the old receiver: 5 and 6 accepted, 0 and 4 stale forever
example : (runSeq (fun _ => none) [⟨1, 5, 100⟩, ⟨1, 6, 200⟩, ⟨1, 0, 1⟩, ⟨1, 4, 1⟩]).2
    = [⟨1, 5, 100⟩, ⟨1, 6, 200⟩] := by decide

-- fixed start 0: turn 5 on a fresh session is a gap, turn 0 is accepted
example : (receiveSeqFrom (fun _ => 0) (fun _ => none) ⟨1, 5, 100⟩).1 = .gap := by decide
example : (receiveSeqFrom (fun _ => 0) (fun _ => none) ⟨1, 0, 1⟩).1 = .accepted := by decide
example : (runSeqFrom (fun _ => 0) [⟨1, 5, 100⟩, ⟨1, 6, 200⟩, ⟨1, 0, 1⟩, ⟨1, 4, 1⟩]).2
    = [⟨1, 0, 1⟩] := by decide
-- in order, every turn is accepted; a redelivery is a duplicate, not a second accept
example : (runSeqFrom (fun _ => 0) [⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩]).2
    = [⟨1, 0, 1⟩, ⟨1, 1, 2⟩, ⟨1, 2, 3⟩] := by decide
-- sessions are independent
example : (runSeqFrom (fun _ => 0) [⟨1, 0, 1⟩, ⟨2, 1, 9⟩, ⟨2, 0, 8⟩, ⟨2, 1, 9⟩]).2
    = [⟨1, 0, 1⟩, ⟨2, 0, 8⟩, ⟨2, 1, 9⟩] := by decide
-- start 5 reproduces the old run, and then 0 and 4 are stale by design
example : (runSeqFrom (fun _ => 5) [⟨1, 5, 100⟩, ⟨1, 6, 200⟩, ⟨1, 0, 1⟩, ⟨1, 4, 1⟩]).2
    = [⟨1, 5, 100⟩, ⟨1, 6, 200⟩] := by decide
example : (receiveSeqFrom (fun _ => 5) (fun _ => none) ⟨1, 4, 1⟩).1 = .stale := by decide
-- starts differ per session: session 1 began from a snapshot at turn 4, session 2 at 0
def nfStart (s : Nat) : Nat := if s = 1 then 5 else 1
example : (runSeqFrom nfStart [⟨1, 5, 100⟩, ⟨2, 1, 7⟩, ⟨1, 4, 1⟩, ⟨2, 2, 8⟩, ⟨2, 0, 9⟩]).2
    = [⟨1, 5, 100⟩, ⟨2, 1, 7⟩, ⟨2, 2, 8⟩] := by decide
