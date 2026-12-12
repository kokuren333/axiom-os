import AxiomVM.Resume

/-!
# Machine-readable stop reasons (lane 5, thread 13 item 3)

AIX principle: a host or an agent must be able to tell, without
parsing prose, why one `lresume` call returned.

* `StopKind`: `done` / `yield` / `trap` of an `LResult`.
* `BTrap.code`: a stable numeric code per trap reason (1–6, 0 is
  reserved for "no trap"), with a decoder `BTrap.ofCode`.
  `BTrap.ofCode_code` (round trip) gives injectivity, so two
  different reasons never share a code; every other number decodes
  to `none`.
* `BTrap.name`: a stable snake_case name per reason, also injective.
* `LResult.toJson`: one JSON object per result.  `done` carries the
  final stack and the leftover fuel; `trap` carries code and name;
  `yield` carries only its kind, because the yielded state is the
  host's private continuation handle, not public game state
  (thread 13 seq 6).
* `runSlices_kind` / `runSlices_toJson`: the reported stop does not
  depend on how the fuel was sliced (from `runSlices_eq`).

Not covered: a JSON parser, a binary encoding of the yielded state,
and the ABI itself.
-/

namespace AxiomVM

/-- Which of the three ways an `lresume` call returned. -/
inductive StopKind where
  | done
  | yield
  | trap
deriving DecidableEq, Repr

def LResult.kind : LResult → StopKind
  | .done _ _ => .done
  | .yield _ _ => .yield
  | .trap _ => .trap

def StopKind.name : StopKind → String
  | .done => "done"
  | .yield => "yield"
  | .trap => "trap"

/-- Stable numeric code of a trap reason.  `0` is never used. -/
def BTrap.code : BTrap → Nat
  | .vm .stackOverflow => 1
  | .vm .stackUnderflow => 2
  | .vm .typeMismatch => 3
  | .vm .unboundVar => 4
  | .vm .badFinalStack => 5
  | .badJump => 6

/-- Decoder for `BTrap.code`. -/
def BTrap.ofCode : Nat → Option BTrap
  | 1 => some (.vm .stackOverflow)
  | 2 => some (.vm .stackUnderflow)
  | 3 => some (.vm .typeMismatch)
  | 4 => some (.vm .unboundVar)
  | 5 => some (.vm .badFinalStack)
  | 6 => some .badJump
  | _ => none

/-- Stable snake_case name of a trap reason. -/
def BTrap.name : BTrap → String
  | .vm .stackOverflow => "stack_overflow"
  | .vm .stackUnderflow => "stack_underflow"
  | .vm .typeMismatch => "type_mismatch"
  | .vm .unboundVar => "unbound_var"
  | .vm .badFinalStack => "bad_final_stack"
  | .badJump => "bad_jump"

theorem BTrap.ofCode_code (t : BTrap) : BTrap.ofCode t.code = some t := by
  cases t with
  | vm t => cases t <;> rfl
  | badJump => rfl

theorem BTrap.code_injective {t₁ t₂ : BTrap} (h : t₁.code = t₂.code) : t₁ = t₂ := by
  have h₁ := BTrap.ofCode_code t₁
  rw [h, BTrap.ofCode_code] at h₁
  exact (Option.some.inj h₁).symm

theorem BTrap.code_range (t : BTrap) : 1 ≤ t.code ∧ t.code ≤ 6 := by
  cases t with
  | vm t => cases t <;> decide
  | badJump => decide

/-- Every number outside `1..6` is rejected, so a code read from the
wire either names exactly one reason or is refused. -/
theorem BTrap.ofCode_eq_none {n : Nat} (h : n = 0 ∨ 6 < n) : BTrap.ofCode n = none := by
  rcases h with rfl | h
  · rfl
  · match n, h with
    | k + 7, _ => rfl

theorem BTrap.ofCode_some {n : Nat} {t : BTrap} (h : BTrap.ofCode n = some t) : t.code = n := by
  match n, h with
  | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h =>
      simp only [BTrap.ofCode, Option.some.injEq] at h; subst h; rfl
  | 0, h => simp [BTrap.ofCode] at h
  | _ + 7, h => simp [BTrap.ofCode] at h

theorem BTrap.name_injective {t₁ t₂ : BTrap} (h : t₁.name = t₂.name) : t₁ = t₂ := by
  have key : ∀ a b : BTrap, a.name = b.name → a = b := by
    intro a b
    cases a with
    | vm a => cases b with
      | vm b => cases a <;> cases b <;> first | (intro _; rfl) | decide
      | badJump => cases a <;> decide
    | badJump => cases b with
      | vm b => cases b <;> decide
      | badJump => intro _; rfl
  exact key _ _ h

/-- JSON for one stack value. -/
def Value.toJson : Value → String
  | .nat n => "{\"nat\":" ++ toString n ++ "}"
  | .int n => "{\"int\":" ++ toString n ++ "}"
  | .bool b => "{\"bool\":" ++ (if b then "true" else "false") ++ "}"

def jsonList : List String → String
  | [] => "[]"
  | x :: xs => "[" ++ xs.foldl (fun acc y => acc ++ "," ++ y) x ++ "]"

/-- One JSON object per result.  `yield` exposes no machine state. -/
def LResult.toJson : LResult → String
  | .done s f =>
      "{\"kind\":\"done\",\"fuel\":" ++ toString f ++
        ",\"stack\":" ++ jsonList (s.map Value.toJson) ++ "}"
  | .yield _ _ => "{\"kind\":\"yield\"}"
  | .trap t =>
      "{\"kind\":\"trap\",\"code\":" ++ toString t.code ++
        ",\"reason\":\"" ++ t.name ++ "\"}"

theorem LResult.kind_toOutcome_trap (r : LResult) :
    r.kind = .trap ↔ ∃ t, r.toOutcome = .trap t := by
  cases r <;> simp [LResult.kind, LResult.toOutcome]

theorem LResult.kind_toOutcome_yield (r : LResult) :
    r.kind = .yield ↔ r.toOutcome = .outOfFuel := by
  cases r <;> simp [LResult.kind, LResult.toOutcome]

/-- The stop kind reported to the host does not depend on the slicing. -/
theorem runSlices_kind (maxStack : Nat) (env : List Value) (ks : List Nat)
    (code : List LInstr) (s : List Value) :
    (runSlices maxStack env ks code s).kind = (lresume maxStack env ks.sum code s).kind := by
  rw [runSlices_eq]

/-- Neither does the JSON report. -/
theorem runSlices_toJson (maxStack : Nat) (env : List Value) (ks : List Nat)
    (code : List LInstr) (s : List Value) :
    (runSlices maxStack env ks code s).toJson = (lresume maxStack env ks.sum code s).toJson := by
  rw [runSlices_eq]

end AxiomVM
