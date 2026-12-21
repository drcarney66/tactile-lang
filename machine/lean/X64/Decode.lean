/- Strict decoder for the encodings `machine/x64` emits. Anything else is `none`
   (the machine is then stuck): redundant REX, unused addressing forms, non-minimal
   immediates and displacements are all rejected, so the accepted set is exactly the
   set the differential test has to cover. -/
import machine.lean.X64.Instr

namespace X64

/-- Little-endian value of the first `n` bytes. -/
def leN : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0, bs)
  | n + 1, b :: bs =>
    match leN n bs with
    | some (v, rest) => some (b + 256 * v, rest)
    | none => none
  | _ + 1, [] => none

@[inline] def imm8s (b : Nat) : Nat := sext .s8 b
@[inline] def imm32s (v : Nat) : Nat := sext .s32 v
/-- Does a sign-extended 64-bit immediate fit in a signed byte? -/
@[inline] def fits8 (v : Nat) : Bool := Nat.blt v 128 || Nat.ble (two64 - 128) v

/-! A REX prefix is passed around as its byte value, `0` meaning absent. -/
@[inline] def rexW (rex : Nat) : Bool := Nat.beq (rex / 8 % 2) 1
@[inline] def rexR (rex : Nat) : Nat := rex / 4 % 2
@[inline] def rexX (rex : Nat) : Nat := rex / 2 % 2
@[inline] def rexB (rex : Nat) : Nat := rex % 2
@[inline] def has (rex : Nat) : Bool := !Nat.beq rex 0
@[inline] def wsz (rex : Nat) : Sz := bif rexW rex then .s64 else .s32

/-- Register-direct ModRM (mod = 11): `(reg, rm)`. X must be clear and a present REX
    must be needed. -/
def decRR (rex : Nat) : List Nat → Option (Nat × Nat)
  | m :: _ =>
    bif Nat.beq (m / 64) 3 && Nat.beq (rexX rex) 0 && !Nat.beq rex 0x40 then
      some (m / 8 % 8 + 8 * rexR rex, m % 8 + 8 * rexB rex)
    else none
  | [] => none

/-- Opcode-extension ModRM (mod = 11): `(ext, rm)`. R and X must be clear. -/
def decExt (rex : Nat) : List Nat → Option (Nat × Nat)
  | m :: _ =>
    bif Nat.beq (m / 64) 3 && Nat.beq (rexX rex) 0 && Nat.beq (rexR rex) 0 && !Nat.beq rex 0x40 then
      some (m / 8 % 8, m % 8 + 8 * rexB rex)
    else none
  | [] => none

/-- Displacement for `[base + disp]` after ModRM/SIB, in the emitter's minimal form. -/
def decDisp (md rm : Nat) (bs : List Nat) : Option (Nat × Nat) :=
  match md with
  | 0 => bif Nat.beq rm 5 then none else some (0, 0)
  | 1 =>
    match bs with
    | d :: _ => bif Nat.beq d 0 && !Nat.beq rm 5 then none else some (imm8s d, 1)
    | [] => none
  | 2 =>
    match leN 4 bs with
    | some (d, _) => bif fits8 (imm32s d) then none else some (imm32s d, 4)
    | none => none
  | _ => none

/-- `[base + disp]` operand: `(reg, base, disp, length of ModRM..disp)`. A SIB byte is
    present exactly when `rm = 4` and is then `0x24` (no index). -/
def decMem (rex : Nat) : List Nat → Option (Nat × Nat × Nat × Nat)
  | m :: bs =>
    let md := m / 64
    let rm := m % 8
    let reg := m / 8 % 8 + 8 * rexR rex
    let base := rm + 8 * rexB rex
    bif !Nat.beq (rexX rex) 0 then none
    else bif Nat.beq rm 4 then
      match bs with
      | s :: bs' =>
        bif Nat.beq s 0x24 then
          match decDisp md rm bs' with
          | some (d, n) => some (reg, base, d, n + 2)
          | none => none
        else none
      | [] => none
    else
      match decDisp md rm bs with
      | some (d, n) => some (reg, base, d, n + 1)
      | none => none
  | [] => none

/-- `lea` (REX.W): `[rip + disp32]` or `[base + index * 2^scale + disp]`. -/
def decLea (rex : Nat) : List Nat → Option (Instr × Nat)
  | m :: bs =>
    let md := m / 64
    let rm := m % 8
    let dst := m / 8 % 8 + 8 * rexR rex
    bif !rexW rex then none
    else bif Nat.beq md 0 && Nat.beq rm 5 then
      bif Nat.beq (rexX rex) 0 && Nat.beq (rexB rex) 0 then
        match leN 4 bs with
        | some (d, _) => some (.leaRip dst (imm32s d), 6)
        | none => none
      else none
    else bif Nat.beq rm 4 then
      match bs with
      | s :: bs' =>
        let idx := s / 8 % 8 + 8 * rexX rex
        let base := s % 8 + 8 * rexB rex
        bif Nat.beq idx 4 then none
        else
          match decDisp md (s % 8) bs' with
          | some (d, n) => some (.leaSib dst base idx (s / 64) d, n + 3)
          | none => none
      | [] => none
    else none
  | [] => none

/-- `83 /ext ib` and `81 /ext id` with a register destination. -/
def aluExt : Nat → Option AluOp
  | 0 => some .add
  | 5 => some .sub
  | 7 => some .cmp
  | _ => none

def shExt : Nat → Option ShOp
  | 4 => some .shl
  | 5 => some .shr
  | 7 => some .sar
  | _ => none

/-- Two-byte opcodes (after `0F`), without legacy prefixes. -/
def dec0F (rex : Nat) : List Nat → Option (Instr × Nat)
  | op :: bs =>
    bif Nat.beq op 0x0B then bif has rex then none else some (.ud2, 2)
    else bif Nat.beq op 0x05 then bif has rex then none else some (.syscall, 2)
    else bif Nat.ble 0x80 op && Nat.ble op 0x8F then
      bif has rex then none else
      match leN 4 bs with
      | some (d, _) => some (.jcc (op - 0x80) (imm32s d), 6)
      | none => none
    else bif Nat.ble 0x90 op && Nat.ble op 0x9F then
      match decExt rex bs with
      | some (ext, dst) =>
        bif Nat.beq ext 0 && !rexW rex && (beqB (has rex) (Nat.ble 4 dst))
          then some (.setcc (op - 0x90) dst, 3) else none
      | none =>
        -- `40 0F 9x` names SPL/BPL/SIL/DIL: REX is needed although it sets no bit
        match bs with
        | m :: _ =>
          bif Nat.beq rex 0x40 && Nat.beq (m / 64) 3 && Nat.beq (m / 8 % 8) 0 && Nat.ble 4 (m % 8)
            then some (.setcc (op - 0x90) (m % 8), 3) else none
        | [] => none
    else bif Nat.beq op 0xB6 then
      match bs with
      | m :: _ =>
        let dst := m / 8 % 8 + 8 * rexR rex
        let src := m % 8 + 8 * rexB rex
        bif Nat.beq (m / 64) 3 && !rexW rex && Nat.beq (rexX rex) 0
              && (beqB (has rex) (Nat.ble 8 dst || Nat.ble 4 src))
          then some (.movzxB dst src, 3) else none
      | [] => none
    else bif Nat.ble 0x40 op && Nat.ble op 0x4F then
      match decRR rex bs with
      | some (reg, rm) => some (.cmovcc (op - 0x40) (wsz rex) reg rm, 3)
      | none => none
    else bif Nat.beq op 0xAF then
      match decRR rex bs with
      | some (reg, rm) => some (.imul (wsz rex) reg rm, 3)
      | none => none
    else bif Nat.ble 0xC8 op && Nat.ble op 0xCF then
      bif Nat.beq (rexR rex) 0 && Nat.beq (rexX rex) 0 && !Nat.beq rex 0x40
        then some (.bswap (wsz rex) (op - 0xC8 + 8 * rexB rex), 2) else none
    else none
  | [] => none

/-- One-byte opcodes and everything behind them. The length excludes the REX prefix. -/
def decOp (rex : Nat) : List Nat → Option (Instr × Nat)
  | op :: bs =>
    let alu (o : AluOp) : Option (Instr × Nat) :=
      match decRR rex bs with
      | some (reg, rm) => some (.aluRR o (wsz rex) rm reg, 2)
      | none => none
    bif Nat.beq op 0x01 then alu .add
    else bif Nat.beq op 0x09 then alu .or_
    else bif Nat.beq op 0x21 then alu .and_
    else bif Nat.beq op 0x29 then alu .sub
    else bif Nat.beq op 0x31 then alu .xor
    else bif Nat.beq op 0x39 then alu .cmp
    else bif Nat.beq op 0x85 then alu .test_
    else bif Nat.beq op 0x89 then
      match decRR rex bs with
      | some (reg, rm) => some (.movRR (wsz rex) rm reg, 2)
      | none =>
        match decMem rex bs with
        | some (reg, base, d, n) =>
          bif Nat.beq rex 0x40 then none else some (.store (wsz rex) base d reg, n + 1)
        | none => none
    else bif Nat.beq op 0x8B then
      match decMem rex bs with
      | some (reg, base, d, n) =>
        bif Nat.beq rex 0x40 then none else some (.load (wsz rex) reg base d, n + 1)
      | none => none
    else bif Nat.beq op 0x88 || Nat.beq op 0x8A then
      match decMem rex bs with
      | some (reg, base, d, n) =>
        bif !rexW rex && (beqB (has rex) (Nat.ble 4 reg || Nat.ble 8 base)) then
          bif Nat.beq op 0x88 then some (.store .s8 base d reg, n + 1)
          else some (.load .s8 reg base d, n + 1)
        else none
      | none => none
    else bif Nat.beq op 0x8D then decLea rex bs
    else bif Nat.beq op 0x83 then
      match decExt rex bs with
      | some (ext, rm) =>
        match aluExt ext, bs with
        | some o, _ :: i :: _ => some (.aluRI o (wsz rex) rm (imm8s i), 3)
        | _, _ => none
      | none =>
        match bs with
        | 0x0C :: 0x24 :: 0x00 :: _ => bif Nat.beq rex 0x48 then some (.probe, 4) else none
        | _ => none
    else bif Nat.beq op 0x81 then
      match decExt rex bs, bs with
      | some (ext, rm), _ :: imm =>
        match aluExt ext, leN 4 imm with
        | some o, some (v, _) =>
          bif fits8 (imm32s v) then none else some (.aluRI o (wsz rex) rm (imm32s v), 6)
        | _, _ => none
      | _, _ => none
    else bif Nat.beq op 0x0F then dec0F rex bs
    else bif Nat.ble 0x50 op && Nat.ble op 0x5F then
      bif Nat.beq rex 0 || Nat.beq rex 0x41 then
        bif Nat.blt op 0x58 then some (.push (op - 0x50 + 8 * rexB rex), 1)
        else some (.pop (op - 0x58 + 8 * rexB rex), 1)
      else none
    else bif Nat.ble 0x70 op && Nat.ble op 0x7F then
      match bs with
      | d :: _ => bif has rex then none else some (.jcc (op - 0x70) (imm8s d), 2)
      | [] => none
    else bif Nat.beq op 0x90 then bif has rex then none else some (.nop, 1)
    else bif Nat.beq op 0x99 then
      bif Nat.beq rex 0 then some (.cdqCqo .s32, 1)
      else bif Nat.beq rex 0x48 then some (.cdqCqo .s64, 1) else none
    else bif Nat.ble 0xB8 op && Nat.ble op 0xBF then
      bif Nat.beq (rexR rex) 0 && Nat.beq (rexX rex) 0 && !Nat.beq rex 0x40 then
        let dst := op - 0xB8 + 8 * rexB rex
        bif rexW rex then
          match leN 8 bs with
          | some (v, _) => some (.movRI .s64 dst v, 9)
          | none => none
        else
          match leN 4 bs with
          | some (v, _) => some (.movRI .s32 dst v, 5)
          | none => none
      else none
    else bif Nat.beq op 0xC1 then
      match decExt rex bs, bs with
      | some (ext, rm), _ :: c :: _ =>
        match shExt ext with
        | some o => some (.shiftI o (wsz rex) rm c, 3)
        | none => none
      | _, _ => none
    else bif Nat.beq op 0xD3 then
      match decExt rex bs with
      | some (ext, rm) =>
        match shExt ext with
        | some o => some (.shiftCl o (wsz rex) rm, 2)
        | none => none
      | none => none
    else bif Nat.beq op 0xC3 then bif has rex then none else some (.ret, 1)
    else bif Nat.beq op 0xE8 || Nat.beq op 0xE9 then
      bif has rex then none else
      match leN 4 bs with
      | some (d, _) =>
        bif Nat.beq op 0xE8 then some (.call (imm32s d), 5) else some (.jmp (imm32s d), 5)
      | none => none
    else bif Nat.beq op 0xF7 then
      match decExt rex bs with
      | some (ext, rm) =>
        match ext with
        | 2 => some (.not_ (wsz rex) rm, 2)
        | 4 => some (.mul1 (wsz rex) rm, 2)
        | 6 => some (.div1 (wsz rex) rm, 2)
        | 7 => some (.idiv1 (wsz rex) rm, 2)
        | _ => none
      | none => none
    else bif Nat.beq op 0xFF then
      match decExt rex bs with
      | some (ext, rm) =>
        bif Nat.beq ext 2 && (Nat.beq rex 0 || Nat.beq rex 0x41) then some (.callR rm, 2) else none
      | none => none
    else none
  | [] => none

/-- Split off an optional REX prefix. -/
def splitRex : List Nat → Nat × List Nat
  | b :: bs => bif Nat.ble 0x40 b && Nat.ble b 0x4F then (b, bs) else (0, b :: bs)
  | [] => (0, [])

@[inline] def addLen (k : Nat) : Option (Instr × Nat) → Option (Instr × Nat)
  | some (i, n) => some (i, n + k)
  | none => none

@[inline] def rexLen (rex : Nat) : Nat := bif Nat.beq rex 0 then 0 else 1

/-- After `66`: 16-bit load/store, or `66 F2 .. 0F 38 F1` (crc32 with a 16-bit source). -/
def dec66 (bs : List Nat) : Option (Instr × Nat) :=
  match bs with
  | 0xF2 :: bs =>
    let (rex, rest) := splitRex bs
    match rest with
    | 0x0F :: 0x38 :: 0xF1 :: m =>
      match decRR rex m with
      | some (reg, rm) => bif rexW rex then none else some (.crc32 .s16 reg rm, 6 + rexLen rex)
      | none => none
    | _ => none
  | _ =>
    let (rex, rest) := splitRex bs
    match rest with
    | op :: m =>
      bif Nat.beq op 0x89 || Nat.beq op 0x8B then
        match decMem rex m with
        | some (reg, base, d, n) =>
          bif !rexW rex && (beqB (has rex) (Nat.ble 8 reg || Nat.ble 8 base)) then
            bif Nat.beq op 0x89 then some (.store .s16 base d reg, n + 2 + rexLen rex)
            else some (.load .s16 reg base d, n + 2 + rexLen rex)
          else none
        | none => none
      else none
    | [] => none

/-- After `F2`: crc32 with an 8, 32 or 64-bit source. -/
def decF2 (bs : List Nat) : Option (Instr × Nat) :=
  let (rex, rest) := splitRex bs
  match rest with
  | 0x0F :: 0x38 :: op :: m =>
    bif Nat.beq op 0xF1 then
      match decRR rex m with
      | some (reg, rm) => some (.crc32 (wsz rex) reg rm, 5 + rexLen rex)
      | none => none
    else bif Nat.beq op 0xF0 then
      match m with
      | b :: _ =>
        let dst := b / 8 % 8 + 8 * rexR rex
        let src := b % 8 + 8 * rexB rex
        bif Nat.beq (b / 64) 3 && !rexW rex && Nat.beq (rexX rex) 0
              && (beqB (has rex) (Nat.ble 8 dst || Nat.ble 4 src))
          then some (.crc32 .s8 dst src, 5 + rexLen rex) else none
      | [] => none
    else none
  | _ => none

/-- After `F3`: lzcnt, tzcnt, popcnt. -/
def decF3 (bs : List Nat) : Option (Instr × Nat) :=
  let (rex, rest) := splitRex bs
  match rest with
  | 0x0F :: op :: m =>
    let cnt : Option CntOp :=
      bif Nat.beq op 0xBD then some .lzcnt
      else bif Nat.beq op 0xBC then some .tzcnt
      else bif Nat.beq op 0xB8 then some .popcnt else none
    match cnt, decRR rex m with
    | some c, some (reg, rm) => some (.bitCnt c (wsz rex) reg rm, 4 + rexLen rex)
    | _, _ => none
  | _ => none

/-- Decode one instruction at the head of `bs`: the instruction and its length. -/
def decode : List Nat → Option (Instr × Nat)
  | [] => none
  | b :: t =>
    bif Nat.beq b 0x66 then dec66 t
    else bif Nat.beq b 0xF2 then decF2 t
    else bif Nat.beq b 0xF3 then decF3 t
    else
      let (rex, rest) := splitRex (b :: t)
      addLen (rexLen rex) (decOp rex rest)

end X64
