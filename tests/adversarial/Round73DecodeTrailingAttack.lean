import AxiomVM.Encoding
import AxiomProofs.GuestStackColumns

/-! Lane 3 round 73: the product decoder accepts a phantom instruction
    and rejects the byte-padded wire form (R73-2, executed).

    Lane 1 round 87 (56fb1df) pinned C's decode column on the exact
    84-bit form (`decodePositions_C = [7, …, 84]`), and dot seq510
    matched those 15 positions against two QEMU UART logs. This file
    probes what the decoder does OFF the pinned form — the bitstrings
    a receiver actually sees on the wire.

    Two facts, both `decide`-pinned on the product definitions
    (`decodeCode` / `decodePositions` from `src/AxiomVM/Encoding.lean`,
    C's bitstream from the product parser via `codeOf`):

    1. Phantom instruction: appending exactly 5 zero bits to C's
       84-bit encoding decodes as C PLUS one extra instruction,
       `.pushNat 0` (tag `0000` + unary `0`). The decoder returns
       `some (codeC ++ [.pushNat 0])` — a program no Raw compiles to,
       silently admitted. `decodeCode`'s own docstring says "trailing
       garbage is a decode error, not ignored", but that holds only
       for trailing bits that fail to form an instruction; trailing
       bits that DO form one extend the program instead. Same for
       `decodePositions`: 16 positions ending at 89. (Control: the
       same 5-bit extension appends `.pushNat 0` to A as well, so
       the mechanism is generic, not C-specific.)

    2. Wire-form rejection: the byte-padded wire form — C's 84 bits
       plus the 4 zero padding bits to the 88-bit byte boundary
       (the hex `14290520a4148290520a40` all lanes quote) — decodes
       to `none` in BOTH `decodeCode` and `decodePositions` (tag
       `0000` then `decodeNat [] = none`). So the product decoder
       rejects the exact packets dot's QEMU work sends and receives.
       The pinned columns cover only the unpadded 84-bit form; where
       padding is stripped, and by whom, is not pinned anywhere in
       the repo — the host-side decode and the wire form disagree,
       and the guest evidently decodes by some other rule (R68-3:
       test ELF not in repo, so the guest side cannot be re-run
       here). This is a seam, not a claim about the guest: the
       Lean-side facts are the rejection and the phantom extension.

    Scope: host-side Lean checks on fixed strings only (Lean 4.36.0).
    No `src/` change, no verifier or trust-boundary change. All pins
    are `decide`.
-/

open AxiomLang AxiomVM
open AxiomProofs.GuestStackColumns

set_option maxRecDepth 10000

/-- Five trailing zero bits decode as one extra `.pushNat 0`
    instruction appended to C (product decoder). -/
theorem decode_phantom_pushNat73 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, false, false, false, false]))
      = (codeOf "1+1+1+1+1+1+1+1").map (fun code => code ++ [.pushNat 0]) := by
  decide

/-- The byte-padded wire form (84 + 4 zero padding bits = 88 bits)
    is REJECTED by the product decoder. -/
theorem decode_wire_padding_rejected73 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, false, false, false]))
      = none := by
  decide

/-- Same phantom extension in the position walker: 16 positions,
    the 16th ending at bit 89. -/
theorem decodePositions_phantom73 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodePositions (encodeCode code ++ [false, false, false, false, false]))
      = some [7, 14, 18, 25, 29, 36, 40, 47, 51, 58, 62, 69, 73, 80, 84, 89] := by
  decide

/-- The position walker also rejects the byte-padded wire form. -/
theorem decodePositions_wire_padding_none73 :
    (codeOf "1+1+1+1+1+1+1+1").bind
      (fun code => decodePositions (encodeCode code ++ [false, false, false, false]))
      = none := by
  decide

/-- Control: the phantom extension is generic — A gains `.pushNat 0`
    from the same 5 trailing zero bits. -/
theorem decode_phantom_pushNat_A73 :
    (codeOf "1+1+1+1+1+1+1").bind
      (fun code => decodeCode (encodeCode code ++ [false, false, false, false, false]))
      = (codeOf "1+1+1+1+1+1+1").map (fun code => code ++ [.pushNat 0]) := by
  decide

#print axioms decode_phantom_pushNat73
#print axioms decode_wire_padding_rejected73
#print axioms decodePositions_phantom73
#print axioms decodePositions_wire_padding_none73
#print axioms decode_phantom_pushNat_A73
