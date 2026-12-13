import AxiomProofs.Checker
import AxiomVM.SessionEntry
import AxiomProofs.CompileDepthTail

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.CompileDepth AxiomProofs.CompileDepthTail
namespace ReceivedPeakNine

theorem cost {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ c, compile e = some c → c.length ≤ e.erase.weight := by
  induction e <;> intro c hc <;> rw [compile] at hc <;>
    simp only [Expr.erase, Raw.weight] <;>
    (try split at hc) <;> try contradiction
  all_goals cases hc <;> simp only [List.length_append, List.length_cons, List.length_nil]
  all_goals grind

/-- A push gains at most one and a select loses at most two. -/
theorem density (c : List Instr) :
    0 ≤ 2 * (c.length : Int) + depthAfter c ∧
    3 * peakDepth c ≤ 2 * (c.length : Int) + depthAfter c := by
  induction c with
  | nil => simp [depthAfter, peakDepth]
  | cons i c ih =>
    have h : -2 ≤ instrDelta i ∧ instrDelta i ≤ 1 := by
      cases i <;> simp [instrDelta]
    simp only [depthAfter, peakDepth, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    rw [Int.max_def]
    split <;> constructor <;> omega

theorem shortest {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) {c : List Instr}
    (hc : compile e = some c) (hp : 8 < peakDepth c) : 13 ≤ c.length := by
  have := (density c).2
  rw [compile_depth e hc] at this
  omega

theorem fixedBounds {x : Raw} {c : List Instr}
    (hc : (checkClosedWeighted sessionCap .int x).bind compile = some c) :
    c.length ≤ x.weight ∧ x.weight ≤ 20 ∧ (8 < peakDepth c → 13 ≤ x.weight) := by
  unfold checkClosedWeighted at hc
  split at hc
  next hw =>
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨τ,v,hv,eq⟩ := expect_erase he
    have l := cost e c h
    rw [eq, infer_erase x [] τ v hv] at l
    exact ⟨l, hw, fun hp => Nat.le_trans (shortest e h hp) l⟩
  next => contradiction

theorem noLongCode (x : Raw) (c : List Instr) (h : 20 < c.length) :
    (checkClosedWeighted sessionCap .int x).bind compile ≠ some c := by
  intro hc
  obtain ⟨a,b,_⟩ := fixedBounds hc
  omega
#print axioms fixedBounds

def nest : Nat → Raw → Raw
  | 0, x => x
  | n+1, x => .ite (.litBool false) (.litInt 0) (nest n x)

def received (x : Raw) := (sessionBootRaw x).map fun a =>
  a.rs.st.ready.map fun p => (p.maxStack, p.code, p.stack, p.env)

def program (v : Int) : List Instr :=
  (List.replicate 4 [Instr.pushBool false, .pushInt 0]).flatten ++
    [.pushInt v] ++ List.replicate 4 .select

/-- These are VM and fit checks. SessionEntry itself does not re-stamp. -/
def witness (v : Int) : Bool :=
  let x := nest 4 (.litInt v)
  let c := program v
  decide (received x = some [(9,c,[],[])] ∧ c.length = 13 ∧
    peakDepth c = 9 ∧ x.weight = 13 + v.natAbs) &&
  match execPartial 8 [] 3 c [], execPartial 9 [] 3 c [] with
  | .suspended r s 3, .suspended t a 3 =>
    decide (r = t ∧ s = a ∧ (s.length : Int) + peakDepth r = 9) &&
    match execPartial 8 [] r.length r s, execPartial 9 [] t.length t a with
    | .trapped .stackOverflow 6, .done [.int w] 10 => w == v
    | _, _ => false
  | _, _ => false

example : witness 0 = true ∧ witness 7 = true := by decide
example : (nest 4 (.litInt 8)).weight = 21 ∧
    (received (nest 4 (.litInt 8))).isNone = true := by decide
#print axioms shortest

def outcome (n : Nat) :=
  (sessionRunRaw 3 8 20 (nest n (.litInt 0))).map fun (s,u) =>
    (s.finished,s.trapped,u)

example : outcome 4 = some ([(1,[.int 0])],[],13) := by decide
example : outcome 6 = some ([],[(1,.stackOverflow)],10) := by decide
end ReceivedPeakNine
