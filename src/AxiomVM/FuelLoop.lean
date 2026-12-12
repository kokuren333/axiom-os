import AxiomVM.Diagnose
import AxiomVM.StopReason
import AxiomVM.Kernel

/-!
# Lane 5: loop location of a fuel stop, and one code space for host stops

Thread 11 decision (seq 63, item 5): no loop-count cap, fuel only, and
the fuel log names the loop.  astra (seq 93, item 3) asked for examples
in which "fuel ran out in this loop" and "the input is out of range"
get different codes.

* `lresumeM` is `lresume` that also remembers the most recent loop
  iteration it started: the loop body and the iterations left after it.
  `lresumeM_fst` proves the result part is exactly `lresume`, so the
  mark adds information and changes nothing.
* `lloops code` lists every loop body of `code` in pre-order (nested
  bodies included).  `lresumeM_mark_mem` proves the reported body is one
  of the program's own loops, so `loopIndex` (its position in that list)
  is a static location: `loopIndex_spec`.
* `StopClass` puts compile refusals (101–106), traps (201–206), fuel
  stops (300) and input refusals (401) in one numeric space.
  `StopClass.code_injective` proves no two classes share a number, and
  `fuel_code_ne_input_code` is the requested pair in general form.
* `inputStop` depends on the sent value alone; `inputStop_sendWire`
  proves every state refuses the send when it reports.

Honest limits:
* The mark is the most recent loop iteration *started*, which is not
  always the innermost loop still running: after an inner loop finishes,
  the outer body may run out of fuel and the mark still names the inner
  loop.  The enclosing-loop stack is not reported.
* Two loops with identical bodies get the index of the first one.
* `loopIndex` counts loops of the compiled code.  That this order is the
  order of `repeat` nodes in the source is not proved.
* The existing JSON reports already carry a `kind` field; `StopClass`
  is an additional single-number view, not a correction.
-/

namespace AxiomVM

open AxiomLang AxiomVM.Kernel

/-! ### Structural equality on loop code -/

mutual
def LInstr.beq : LInstr → LInstr → Bool
  | .op i, .op j => decide (i = j)
  | .jmp k, .jmp l => decide (k = l)
  | .jmpIfFalse k, .jmpIfFalse l => decide (k = l)
  | .pick d, .pick e => decide (d = e)
  | .nip, .nip => true
  | .loop b, .loop c => lbeq b c
  | _, _ => false

def lbeq : List LInstr → List LInstr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && lbeq as bs
  | _, _ => false
end

mutual
theorem LInstr.beq_refl : ∀ a : LInstr, a.beq a = true
  | .op _ => by simp [LInstr.beq]
  | .jmp _ => by simp [LInstr.beq]
  | .jmpIfFalse _ => by simp [LInstr.beq]
  | .pick _ => by simp [LInstr.beq]
  | .nip => by simp [LInstr.beq]
  | .loop b => by simp only [LInstr.beq]; exact lbeq_refl b

theorem lbeq_refl : ∀ p : List LInstr, lbeq p p = true
  | [] => by simp [lbeq]
  | a :: p => by simp only [lbeq, Bool.and_eq_true]; exact ⟨LInstr.beq_refl a, lbeq_refl p⟩
end

mutual
theorem LInstr.eq_of_beq : ∀ a b : LInstr, a.beq b = true → a = b
  | .op _, .op _, h => by simpa [LInstr.beq] using h
  | .jmp _, .jmp _, h => by simpa [LInstr.beq] using h
  | .jmpIfFalse _, .jmpIfFalse _, h => by simpa [LInstr.beq] using h
  | .pick _, .pick _, h => by simpa [LInstr.beq] using h
  | .nip, .nip, _ => rfl
  | .loop b, .loop c, h => by
      simp only [LInstr.beq] at h
      rw [eq_of_lbeq b c h]
  | .op _, .jmp _, h | .op _, .jmpIfFalse _, h | .op _, .pick _, h
  | .op _, .nip, h | .op _, .loop _, h
  | .jmp _, .op _, h | .jmp _, .jmpIfFalse _, h | .jmp _, .pick _, h
  | .jmp _, .nip, h | .jmp _, .loop _, h
  | .jmpIfFalse _, .op _, h | .jmpIfFalse _, .jmp _, h
  | .jmpIfFalse _, .pick _, h | .jmpIfFalse _, .nip, h | .jmpIfFalse _, .loop _, h
  | .pick _, .op _, h | .pick _, .jmp _, h | .pick _, .jmpIfFalse _, h
  | .pick _, .nip, h | .pick _, .loop _, h
  | .nip, .op _, h | .nip, .jmp _, h | .nip, .jmpIfFalse _, h
  | .nip, .pick _, h | .nip, .loop _, h
  | .loop _, .op _, h | .loop _, .jmp _, h | .loop _, .jmpIfFalse _, h
  | .loop _, .pick _, h | .loop _, .nip, h => by simp [LInstr.beq] at h

theorem eq_of_lbeq : ∀ p q : List LInstr, lbeq p q = true → p = q
  | [], [], _ => rfl
  | a :: p, b :: q, h => by
      simp only [lbeq, Bool.and_eq_true] at h
      rw [LInstr.eq_of_beq a b h.1, eq_of_lbeq p q h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [lbeq] at h
end

/-! ### The program's loops -/

mutual
/-- The loop bodies inside one instruction, pre-order. -/
def LInstr.loops : LInstr → List (List LInstr)
  | .loop b => b :: lloops b
  | _ => []

/-- Every loop body of `code`, pre-order (nested bodies included). -/
def lloops : List LInstr → List (List LInstr)
  | [] => []
  | i :: is => i.loops ++ lloops is
end

theorem lloops_append (p q : List LInstr) : lloops (p ++ q) = lloops p ++ lloops q := by
  induction p with
  | nil => simp [lloops]
  | cons i p ih => simp [lloops, ih, List.append_assoc]

theorem lloops_drop_subset : ∀ (c : List LInstr) (k : Nat), lloops (c.drop k) ⊆ lloops c
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | i :: c, k + 1 => by
      simp only [List.drop_succ_cons, lloops]
      exact (lloops_drop_subset c k).trans (List.subset_append_right _ _)

/-- Position of a loop body among the program's loops. -/
def loopIndex (code body : List LInstr) : Nat :=
  (lloops code).findIdx (fun b => lbeq b body)

/-- A body that is one of the program's loops has an index, and the
    index points back at that body. -/
theorem loopIndex_spec {code body : List LInstr} (h : body ∈ lloops code) :
    ∃ hlt : loopIndex code body < (lloops code).length,
      (lloops code)[loopIndex code body] = body := by
  have hex : ∃ x, x ∈ lloops code ∧ lbeq x body = true := ⟨body, h, lbeq_refl body⟩
  have hlt : loopIndex code body < (lloops code).length :=
    List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  exact eq_of_lbeq _ _ (List.findIdx_getElem (w := hlt))

/-! ### Run with a loop mark -/

/-- The most recent loop iteration started: its body, and how many
    iterations are left after this one. -/
structure LoopMark where
  body : List LInstr
  left : Nat

/-- `lresume` that also returns the most recent loop iteration it
    started (or the mark it was given, if it started none). -/
def lresumeM (maxStack : Nat) (env : List Value) :
    Nat → List LInstr → List Value → Option LoopMark → LResult × Option LoopMark
  | fuel, [], s, m => (.done s fuel, m)
  | 0, code@(_ :: _), s, m => (.yield code s, m)
  | fuel + 1, .op i :: code, s, m =>
      match step maxStack env i s with
      | .error t => (.trap (.vm t), m)
      | .ok s' => lresumeM maxStack env fuel code s' m
  | fuel + 1, .jmp k :: code, s, m =>
      if k ≤ code.length then lresumeM maxStack env fuel (code.drop k) s m
      else (.trap .badJump, m)
  | fuel + 1, .jmpIfFalse k :: code, s, m =>
      if k ≤ code.length then
        match s with
        | .bool true :: s' => lresumeM maxStack env fuel code s' m
        | .bool false :: s' => lresumeM maxStack env fuel (code.drop k) s' m
        | _ :: _ => (.trap (.vm .typeMismatch), m)
        | [] => (.trap (.vm .stackUnderflow), m)
      else (.trap .badJump, m)
  | fuel + 1, .pick d :: code, s, m =>
      match s[d]? with
      | none => (.trap (.vm .stackUnderflow), m)
      | some v =>
          if s.length < maxStack then lresumeM maxStack env fuel code (v :: s) m
          else (.trap (.vm .stackOverflow), m)
  | fuel + 1, .nip :: code, a :: _ :: s, m => lresumeM maxStack env fuel code (a :: s) m
  | _ + 1, .nip :: _, _, m => (.trap (.vm .stackUnderflow), m)
  | fuel + 1, .loop _ :: code, .nat 0 :: s, m => lresumeM maxStack env fuel code s m
  | fuel + 1, .loop body :: code, .nat (n + 1) :: s, _ =>
      lresumeM maxStack env fuel
        (body ++ (.nip :: .op (.pushNat n) :: .loop body :: code)) s (some ⟨body, n⟩)
  | _ + 1, .loop _ :: _, _ :: _, m => (.trap (.vm .typeMismatch), m)
  | _ + 1, .loop _ :: _, [], m => (.trap (.vm .stackUnderflow), m)

/-- The mark changes nothing: the result part is exactly `lresume`. -/
theorem lresumeM_fst (maxStack : Nat) (env : List Value) :
    ∀ (fuel : Nat) (code : List LInstr) (s : List Value) (m : Option LoopMark),
      (lresumeM maxStack env fuel code s m).1 = lresume maxStack env fuel code s
  | fuel, [], s, m => by simp only [lresumeM, lresume]
  | 0, _ :: _, s, m => by simp only [lresumeM, lresume]
  | fuel + 1, .op i :: code, s, m => by
      cases h : step maxStack env i s with
      | error t => simp only [lresumeM, lresume, h]
      | ok s' => simp only [lresumeM, lresume, h]; exact lresumeM_fst maxStack env fuel code s' m
  | fuel + 1, .jmp k :: code, s, m => by
      by_cases hk : k ≤ code.length
      · simp only [lresumeM, lresume, hk, ↓reduceIte]; exact lresumeM_fst maxStack env fuel _ s m
      · simp only [lresumeM, lresume, hk, ↓reduceIte]
  | fuel + 1, .jmpIfFalse k :: code, s, m => by
      by_cases hk : k ≤ code.length
      · simp only [lresumeM, lresume, hk, ↓reduceIte]
        match s with
        | .bool true :: s' => exact lresumeM_fst maxStack env fuel code s' m
        | .bool false :: s' => exact lresumeM_fst maxStack env fuel _ s' m
        | .nat _ :: _ => rfl
        | .int _ :: _ => rfl
        | [] => rfl
      · simp only [lresumeM, lresume, hk, ↓reduceIte]
  | fuel + 1, .pick d :: code, s, m => by
      cases h : s[d]? with
      | none => simp only [lresumeM, lresume, h]
      | some v =>
          by_cases hl : s.length < maxStack
          · simp only [lresumeM, lresume, h, hl, ↓reduceIte]
            exact lresumeM_fst maxStack env fuel code _ m
          · simp only [lresumeM, lresume, h, hl, ↓reduceIte]
  | fuel + 1, .nip :: code, [], m => by simp only [lresumeM, lresume]
  | fuel + 1, .nip :: code, [_], m => by simp only [lresumeM, lresume]
  | fuel + 1, .nip :: code, a :: b :: s, m => by
      simp only [lresumeM, lresume]; exact lresumeM_fst maxStack env fuel code _ m
  | fuel + 1, .loop body :: code, [], m => by simp only [lresumeM, lresume]
  | fuel + 1, .loop body :: code, .nat 0 :: s, m => by
      simp only [lresumeM, lresume]; exact lresumeM_fst maxStack env fuel code s m
  | fuel + 1, .loop body :: code, .nat (n + 1) :: s, m => by
      simp only [lresumeM, lresume]; exact lresumeM_fst maxStack env fuel _ s _
  | fuel + 1, .loop body :: code, .int _ :: s, m => by simp only [lresumeM, lresume]
  | fuel + 1, .loop body :: code, .bool _ :: s, m => by simp only [lresumeM, lresume]

/-- Whatever code the run reaches, its loops are loops of `code0`, and
    so is every mark it reports. -/
theorem lresumeM_mark_sub (maxStack : Nat) (env : List Value) (code0 : List LInstr) :
    ∀ (fuel : Nat) (code : List LInstr) (s : List Value) (m : Option LoopMark),
      lloops code ⊆ lloops code0 →
      (∀ mk, m = some mk → mk.body ∈ lloops code0) →
      ∀ mk, (lresumeM maxStack env fuel code s m).2 = some mk → mk.body ∈ lloops code0
  | fuel, [], s, m, _, hm => by simp only [lresumeM]; exact hm
  | 0, _ :: _, s, m, _, hm => by simp only [lresumeM]; exact hm
  | fuel + 1, i :: code, s, m, hc, hm => by
      have hc' : lloops code ⊆ lloops code0 := fun x hx =>
        hc (by simp only [lloops, List.mem_append]; exact Or.inr hx)
      cases i with
      | op i =>
          cases h : step maxStack env i s with
          | error t => simp only [lresumeM, h]; exact hm
          | ok s' => simp only [lresumeM, h]; exact lresumeM_mark_sub maxStack env code0 fuel code s' m hc' hm
      | jmp k =>
          by_cases hk : k ≤ code.length
          · simp only [lresumeM, hk, ↓reduceIte]
            exact lresumeM_mark_sub maxStack env code0 fuel _ s m
              ((lloops_drop_subset code k).trans hc') hm
          · simp only [lresumeM, hk, ↓reduceIte]; exact hm
      | jmpIfFalse k =>
          by_cases hk : k ≤ code.length
          · simp only [lresumeM, hk, ↓reduceIte]
            match s with
            | .bool true :: s' => exact lresumeM_mark_sub maxStack env code0 fuel code s' m hc' hm
            | .bool false :: s' =>
                exact lresumeM_mark_sub maxStack env code0 fuel _ s' m
                  ((lloops_drop_subset code k).trans hc') hm
            | .nat _ :: _ => exact hm
            | .int _ :: _ => exact hm
            | [] => exact hm
          · simp only [lresumeM, hk, ↓reduceIte]; exact hm
      | pick d =>
          cases h : s[d]? with
          | none => simp only [lresumeM, h]; exact hm
          | some v =>
              by_cases hl : s.length < maxStack
              · simp only [lresumeM, h, hl, ↓reduceIte]
                exact lresumeM_mark_sub maxStack env code0 fuel code _ m hc' hm
              · simp only [lresumeM, h, hl, ↓reduceIte]; exact hm
      | nip =>
          match s with
          | [] => simp only [lresumeM]; exact hm
          | [_] => simp only [lresumeM]; exact hm
          | a :: b :: s => simp only [lresumeM]; exact lresumeM_mark_sub maxStack env code0 fuel code _ m hc' hm
      | loop body =>
          match s with
          | [] => simp only [lresumeM]; exact hm
          | .int _ :: _ => simp only [lresumeM]; exact hm
          | .bool _ :: _ => simp only [lresumeM]; exact hm
          | .nat 0 :: s => simp only [lresumeM]; exact lresumeM_mark_sub maxStack env code0 fuel code s m hc' hm
          | .nat (n + 1) :: s =>
              simp only [lresumeM]
              have hb : body ∈ lloops code0 := hc (by simp [lloops, LInstr.loops])
              have hbs : lloops body ⊆ lloops code0 := fun x hx =>
                hc (by simp only [lloops, LInstr.loops, List.cons_append, List.mem_cons,
                  List.mem_append]; exact Or.inr (Or.inl hx))
              apply lresumeM_mark_sub maxStack env code0 fuel _ s _
              · intro x hx
                simp only [lloops_append, lloops, LInstr.loops, List.nil_append,
                  List.cons_append, List.mem_append, List.mem_cons] at hx
                rcases hx with hx | hx | hx | hx
                · exact hbs hx
                · subst hx; exact hb
                · exact hbs hx
                · exact hc' hx
              · intro mk hmk
                cases hmk
                exact hb

/-- Started with no mark, the reported loop is one of the program's own
    loops, so its index is a static location in the program. -/
theorem lresumeM_mark_mem {maxStack : Nat} {env : List Value} {fuel : Nat}
    {code : List LInstr} {r : LResult} {mk : LoopMark}
    (h : lresumeM maxStack env fuel code [] none = (r, some mk)) :
    mk.body ∈ lloops code :=
  lresumeM_mark_sub maxStack env code fuel code [] none (fun _ hx => hx)
    (fun _ h => by cases h) mk (by rw [h])

/-! ### One code space for host stops -/

/-- Why the host got no value. -/
inductive StopClass where
  | compile (r : CompileReason)
  | trap (t : BTrap)
  | fuel
  | input (r : SendReject)
deriving DecidableEq, Repr

def Kernel.SendReject.code : SendReject → Nat
  | .outOfRange => 1

def Kernel.SendReject.name : SendReject → String
  | .outOfRange => "out_of_range"

namespace StopClass

def code : StopClass → Nat
  | .compile r => 100 + r.code
  | .trap t => 200 + t.code
  | .fuel => 300
  | .input r => 400 + r.code

def ofCode (n : Nat) : Option StopClass :=
  if n = 300 then some .fuel
  else if n = 401 then some (.input .outOfRange)
  else if 100 < n ∧ n < 200 then (CompileReason.ofCode (n - 100)).map .compile
  else if 200 < n ∧ n < 300 then (BTrap.ofCode (n - 200)).map .trap
  else none

theorem compileReason_code_range (r : CompileReason) : 1 ≤ r.code ∧ r.code ≤ 6 := by
  cases r <;> decide

theorem ofCode_code (c : StopClass) : ofCode c.code = some c := by
  cases c with
  | compile r =>
      have h := compileReason_code_range r
      have h1 : ¬ (100 + r.code = 300) := by omega
      have h2 : ¬ (100 + r.code = 401) := by omega
      have h3 : 100 < 100 + r.code ∧ 100 + r.code < 200 := by omega
      simp only [ofCode, code, h1, h2, h3, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
        CompileReason.ofCode_code, Option.map_some]
  | trap t =>
      have h := BTrap.code_range t
      have h1 : ¬ (200 + t.code = 300) := by omega
      have h2 : ¬ (200 + t.code = 401) := by omega
      have h3 : ¬ (100 < 200 + t.code ∧ 200 + t.code < 200) := by omega
      have h4 : 200 < 200 + t.code ∧ 200 + t.code < 300 := by omega
      simp only [ofCode, code, h1, h2, h3, h4, and_self, ↓reduceIte, Nat.add_sub_cancel_left,
        BTrap.ofCode_code, Option.map_some]
  | fuel => rfl
  | input r => cases r; rfl

/-- No two stop classes share a number. -/
theorem code_injective {c d : StopClass} (h : c.code = d.code) : c = d := by
  have hc := ofCode_code c
  rw [h, ofCode_code d] at hc
  exact (Option.some.inj hc).symm

end StopClass

/-- The requested pair: a fuel stop and an input refusal never share a
    code. -/
theorem fuel_code_ne_input_code (r : SendReject) :
    StopClass.fuel.code ≠ (StopClass.input r).code := by
  cases r; decide

/-! ### Reports -/

/-- A host-facing stop: the class, plus the loop location for a fuel
    stop (`loop` index among the program's loops, iterations `left`). -/
structure HostStop where
  cls : StopClass
  loop : Option (Nat × Nat) := none

/-- The stop of a marked run of `code`, if it did not finish. -/
def runStop (code : List LInstr) : LResult × Option LoopMark → Option HostStop
  | (.done _ _, _) => none
  | (.trap t, _) => some ⟨.trap t, none⟩
  | (.yield _ _, m) => some ⟨.fuel, m.map (fun mk => (loopIndex code mk.body, mk.left))⟩

/-- The refusal of a wire send, from the value alone. -/
def inputStop (v : Value) : Option HostStop :=
  (sendWireInputReject v).map (fun r => ⟨.input r, none⟩)

theorem inputStop_eq_some_iff {v : Value} :
    inputStop v = some ⟨.input .outOfRange, none⟩ ↔ packValue v = none := by
  rw [← sendWireInputReject_some_iff]
  unfold inputStop
  cases h : sendWireInputReject v with
  | none => simp
  | some r => cases r; simp

/-- An input stop is a refusal in every kernel state. -/
theorem inputStop_sendWire {v : Value} {hs : HostStop} (h : inputStop v = some hs)
    (st : KernelState) (pid chan : Nat) : sendWire st pid chan v = none := by
  unfold inputStop at h
  cases hr : sendWireInputReject v with
  | none => simp [hr] at h
  | some r => cases r; exact sendWire_none_of_inputReject hr

/-- A fuel stop of a run started with no mark names a loop of the
    program itself (when it names one). -/
theorem runStop_fuel_loop {maxStack : Nat} {env : List Value} {fuel : Nat}
    {code : List LInstr} {hs : HostStop} {i left : Nat}
    (h : runStop code (lresumeM maxStack env fuel code [] none) = some hs)
    (hl : hs.loop = some (i, left)) :
    ∃ mk : LoopMark, ∃ hlt : i < (lloops code).length,
      (lloops code)[i] = mk.body ∧ mk.left = left := by
  cases hrun : lresumeM maxStack env fuel code [] none with
  | mk r m =>
      rw [hrun] at h
      cases r with
      | done => simp [runStop] at h
      | trap t => simp [runStop] at h; subst h; simp at hl
      | yield c s =>
          simp only [runStop, Option.some.injEq] at h
          subst h
          cases m with
          | none => simp at hl
          | some mk =>
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
              obtain ⟨rfl, rfl⟩ := hl
              have hmem := lresumeM_mark_mem hrun
              obtain ⟨hlt, hget⟩ := loopIndex_spec hmem
              exact ⟨mk, hlt, hget, rfl⟩

private def natPair : Option (Nat × Nat) → String
  | none => "null"
  | some (i, n) => "{\"index\":" ++ toString i ++ ",\"left\":" ++ toString n ++ "}"

def HostStop.toJson (h : HostStop) : String :=
  match h.cls with
  | .compile r =>
      "{\"kind\":\"compile_error\",\"code\":" ++ toString h.cls.code ++
        ",\"reason\":\"" ++ r.name ++ "\"}"
  | .trap t =>
      "{\"kind\":\"trap\",\"code\":" ++ toString h.cls.code ++
        ",\"reason\":\"" ++ t.name ++ "\"}"
  | .fuel =>
      "{\"kind\":\"fuel_short\",\"code\":300,\"loop\":" ++ natPair h.loop ++ "}"
  | .input r =>
      "{\"kind\":\"input_rejected\",\"code\":" ++ toString h.cls.code ++
        ",\"reason\":\"" ++ r.name ++ "\"}"

end AxiomVM
