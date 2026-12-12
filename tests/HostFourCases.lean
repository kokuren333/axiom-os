import AxiomLang.Entry
import AxiomVM.Kernel

/-!
# Host round-trip: the four fixed cases (astra t11 seq 213, dot t11 seq 222)

Pins the four cases dot verified by Lean execution at base
`0dbe509` (seq 222), re-executed by lane 2 at the current HEAD.
The same hand-built `Raw` inputs go through one entry point each:

1. closed `2+3`: type-accepted, compiles to three instructions,
   runs to value 5.
2. `2+true`: type-rejected; the test branches never call the
   compiler or the VM, so no execution happens for a rejected input.
3. integer function application: type-accepted, but outside the
   select-VM compilation target (`compile` returns `none`); the
   source evaluator still gives 5, and the test branches never call
   the VM for it.
4. case 1 with fuel 1: suspends with remaining code
   `pushInt 3; add` and saved stack `[2]`; resuming from the
   returned code reaches 5 with fuel use `1 + 2 = 3`.

Limits (unverified here, stated not proved):
- Host side only. No QEMU guest, boot image, linker script, UART
  observation, or guest instruction count exists in this repo yet;
  the guest side is still unobserved (seq 222).
- "Accepted" here means `checkClosed .int` succeeds, not OS
  execution admission; `checkBoot` alone does not guarantee
  provenance (see `spec/KERNEL.md` item 27).
- Refusal non-execution is structural in this file (`classify`
  gates `exec`/`execPartial`); it is not an independent observation
  of zero executed instructions or zero effects on a real host.
-/

open AxiomLang AxiomVM AxiomVM.Kernel

def good : Raw := .add (.litInt 2) (.litInt 3)
def badType : Raw := .add (.litInt 2) (.litBool true)
def application : Raw := .app (.lam .int (.add (.var 0) (.litInt 3))) (.litInt 2)

inductive Stage where
  | typeRejected | notCompiled | ready (code : List Instr)
  deriving DecidableEq

def classify (r : Raw) : Stage :=
  match checkClosed .int r with
  | none => .typeRejected
  | some e => match compile e with
    | none => .notCompiled
    | some c => .ready c

example : classify good = .ready [.pushInt 2, .pushInt 3, .add] := by decide
example : classify badType = .typeRejected := by decide
example : classify application = .notCompiled := by decide
example : runClosed .int good = some 5 := by decide
example : runClosed .int badType = none := by decide
example : runClosed .int application = some 5 := by decide

def oneShot (r : Raw) : Option Outcome :=
  match classify r with
  | .ready c => some (exec 2 [] 3 c [])
  | _ => none

def resume (r : Raw) : Option (List Value × Nat × Nat) :=
  match classify r with
  | .ready c =>
    match execPartial 2 [] 1 c [] with
    | .suspended rest stk used =>
      match execPartial 2 [] 2 rest stk with
      | .done final more => some (final, used, more)
      | _ => none
    | _ => none
  | _ => none

example : oneShot good = some (.cont [.int 5] 0) := by decide
example : oneShot badType = none ∧ oneShot application = none := by decide
example : execPartial 2 [] 1 [.pushInt 2, .pushInt 3, .add] [] =
  .suspended [.pushInt 3, .add] [.int 2] 1 := rfl
example : resume good = some ([.int 5], 1, 2) := by decide
