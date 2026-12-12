import AxiomProofs.NotifyDedup

/-! Lane 5 review tests for the notification receiver model
(thread 13 seq 21–22, thread 11 seq 93 item 5). -/

open AxiomProofs.NotifyDedup

def a : Note := ⟨1, 5, 100⟩   -- session 1, turn 5, digest 100
def aSame : Note := ⟨1, 5, 100⟩
def aOther : Note := ⟨1, 5, 200⟩
def b : Note := ⟨2, 5, 100⟩   -- another session, same turn and digest

-- the four cases of seq 21
example : (receive [] a).1 = .accepted := by decide
example : (receive (receive [] a).2 aSame).1 = .duplicate := by decide
example : (receive (receive [] a).2 aOther).1 = .conflict := by decide
example : (receive (receive [] a).2 b).1 = .accepted := by decide
example : (runKeyed [] [a, aSame, aOther, b]).2 = [a, b] := by decide
-- a conflict leaves the store unchanged
example : (receive (receive [] a).2 aOther).2 = (receive [] a).2 := by decide

-- the comparison model accepts the conflict as a second notification
example : runDigestKeyed [] [a, aSame, aOther, b] = [a, aOther, b] := by decide

-- the seq-store variant
def empty : SeqStore := fun _ => none
def n6 : Note := ⟨1, 6, 300⟩
def n8 : Note := ⟨1, 8, 500⟩
example : (runSeq empty [a, aSame, aOther, b, n6]).2 = [a, b, n6] := by decide
-- after turn 6, a late copy of turn 5 is stale, not a duplicate
example : (receiveSeq (runSeq empty [a, n6]).1 a).1 = .stale := by decide
-- turn 8 after turn 6 is a gap
example : (receiveSeq (runSeq empty [a, n6]).1 n8).1 = .gap := by decide
-- one entry per session: only the last turn is kept
example : (runSeq empty [a, n6]).1 1 = some (6, 300) := by decide
