/- Test-only encoder mirroring the choices of `machine/x64/{emit,probes,trap}.tl`.
   It is not trusted: the harness uses it to produce bytes, then checks the decoder
   against it and the CPU against the model. -/
import machine.lean.X64.Instr

namespace X64.Enc

def le (n v : Nat) : List Nat := (List.range n).map (fun i => v / 256 ^ i % 256)

def rex (w r x b : Bool) : Nat :=
  0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0)

def rexOpt (need w r x b : Bool) : List Nat := if need then [rex w r x b] else []
def modrm (md reg rm : Nat) : Nat := md % 4 * 64 + reg % 8 * 8 + rm % 8
def hi (r : Nat) : Bool := decide (8 ≤ r)
def fits8 (v : Nat) : Bool := decide (v < 128) || decide (two64 - 128 ≤ v)

/-- ModRM, SIB and displacement for `[base + disp]` as `emit_mov_mem_disp` does it. -/
def memOperand (reg base disp : Nat) : List Nat :=
  let bl := base % 8
  let sib := if bl = 4 then [0x24] else []
  if disp = 0 ∧ bl ≠ 5 then modrm 0 reg base :: sib
  else if fits8 disp then modrm 1 reg base :: sib ++ le 1 disp
  else modrm 2 reg base :: sib ++ le 4 disp

def aluOpcode : AluOp → Nat
  | .add => 0x01 | .or_ => 0x09 | .and_ => 0x21 | .sub => 0x29 | .xor => 0x31
  | .cmp => 0x39 | .test_ => 0x85

def aluExtOf : AluOp → Option Nat
  | .add => some 0 | .sub => some 5 | .cmp => some 7 | _ => none

def shExtOf : ShOp → Nat
  | .shl => 4 | .shr => 5 | .sar => 7

def cntOpcode : CntOp → Nat
  | .lzcnt => 0xBD | .tzcnt => 0xBC | .popcnt => 0xB8

def isW64 : Sz → Bool
  | .s64 => true
  | _ => false

/-- `jcc rel8`, used by the probe loop and the signed-division guard. -/
def jcc8 (cc rel : Nat) : List Nat := (0x70 + cc) :: le 1 rel

def encode : Instr → Option (List Nat)
  | .push r => some (rexOpt (hi r) false false false (hi r) ++ [0x50 + r % 8])
  | .pop r => some (rexOpt (hi r) false false false (hi r) ++ [0x58 + r % 8])
  | .movRR w d s =>
    some (rexOpt (isW64 w || hi s || hi d) (isW64 w) (hi s) false (hi d) ++ [0x89, modrm 3 s d])
  | .movRI .s32 d imm => some (rexOpt (hi d) false false false (hi d) ++ ((0xB8 + d % 8) :: le 4 imm))
  | .movRI .s64 d imm => some ([rex true false false (hi d), 0xB8 + d % 8] ++ le 8 imm)
  | .movRI _ _ _ => none
  | .aluRR op w d s =>
    some (rexOpt (isW64 w || hi s || hi d) (isW64 w) (hi s) false (hi d) ++ [aluOpcode op, modrm 3 s d])
  | .aluRI op w d imm =>
    match aluExtOf op with
    | none => none
    | some ext =>
      let pre := rexOpt (isW64 w || hi d) (isW64 w) false false (hi d)
      if fits8 imm then some (pre ++ [0x83, modrm 3 ext d] ++ le 1 imm)
      else some (pre ++ [0x81, modrm 3 ext d] ++ le 4 imm)
  | .probe => some [0x48, 0x83, 0x0C, 0x24, 0x00]
  | .imul w d s =>
    some (rexOpt (isW64 w || hi d || hi s) (isW64 w) (hi d) false (hi s) ++ [0x0F, 0xAF, modrm 3 d s])
  | .not_ w r => some (rexOpt (isW64 w || hi r) (isW64 w) false false (hi r) ++ [0xF7, modrm 3 2 r])
  | .mul1 w r => some (rexOpt (isW64 w || hi r) (isW64 w) false false (hi r) ++ [0xF7, modrm 3 4 r])
  | .div1 w r => some (rexOpt (isW64 w || hi r) (isW64 w) false false (hi r) ++ [0xF7, modrm 3 6 r])
  | .idiv1 w r => some (rexOpt (isW64 w || hi r) (isW64 w) false false (hi r) ++ [0xF7, modrm 3 7 r])
  | .cdqCqo .s32 => some [0x99]
  | .cdqCqo .s64 => some [0x48, 0x99]
  | .cdqCqo _ => none
  | .shiftI op w r imm =>
    some (rexOpt (isW64 w || hi r) (isW64 w) false false (hi r) ++ [0xC1, modrm 3 (shExtOf op) r, imm % 256])
  | .shiftCl op w r =>
    some (rexOpt (isW64 w || hi r) (isW64 w) false false (hi r) ++ [0xD3, modrm 3 (shExtOf op) r])
  | .setcc cc d => some (rexOpt (decide (4 ≤ d)) false false false (hi d) ++ [0x0F, 0x90 + cc, modrm 3 0 d])
  | .movzxB d s =>
    some (rexOpt (hi d || decide (4 ≤ s)) false (hi d) false (hi s) ++ [0x0F, 0xB6, modrm 3 d s])
  | .cmovcc cc w d s =>
    some (rexOpt (isW64 w || hi d || hi s) (isW64 w) (hi d) false (hi s) ++ [0x0F, 0x40 + cc, modrm 3 d s])
  | .leaRip d disp => some ([rex true (hi d) false false, 0x8D, modrm 0 d 5] ++ le 4 disp)
  | .leaSib d b i sc disp =>
    if i = 4 ∨ 3 < sc then none else
    let sib := sc * 64 + i % 8 * 8 + b % 8
    let pre := [rex true (hi d) (hi i) (hi b), 0x8D]
    if disp = 0 ∧ b % 8 ≠ 5 then some (pre ++ [modrm 0 d 4, sib])
    else if fits8 disp then some (pre ++ [modrm 1 d 4, sib] ++ le 1 disp)
    else some (pre ++ [modrm 2 d 4, sib] ++ le 4 disp)
  | .load w d b disp =>
    match w with
    | .s8 => some (rexOpt (decide (4 ≤ d) || hi b) false (hi d) false (hi b) ++ 0x8A :: memOperand d b disp)
    | .s16 => some (0x66 :: rexOpt (hi d || hi b) false (hi d) false (hi b) ++ 0x8B :: memOperand d b disp)
    | .s32 => some (rexOpt (hi d || hi b) false (hi d) false (hi b) ++ 0x8B :: memOperand d b disp)
    | .s64 => some (rex true (hi d) false (hi b) :: 0x8B :: memOperand d b disp)
  | .store w b disp s =>
    match w with
    | .s8 => some (rexOpt (decide (4 ≤ s) || hi b) false (hi s) false (hi b) ++ 0x88 :: memOperand s b disp)
    | .s16 => some (0x66 :: rexOpt (hi s || hi b) false (hi s) false (hi b) ++ 0x89 :: memOperand s b disp)
    | .s32 => some (rexOpt (hi s || hi b) false (hi s) false (hi b) ++ 0x89 :: memOperand s b disp)
    | .s64 => some (rex true (hi s) false (hi b) :: 0x89 :: memOperand s b disp)
  | .bitCnt op w d s =>
    some (0xF3 :: rexOpt (isW64 w || hi d || hi s) (isW64 w) (hi d) false (hi s)
      ++ [0x0F, cntOpcode op, modrm 3 d s])
  | .bswap w r => some (rexOpt (isW64 w || hi r) (isW64 w) false false (hi r) ++ [0x0F, 0xC8 + r % 8])
  | .crc32 w d s =>
    match w with
    | .s8 => some (0xF2 :: rexOpt (hi d || decide (4 ≤ s)) false (hi d) false (hi s) ++ [0x0F, 0x38, 0xF0, modrm 3 d s])
    | .s16 => some (0x66 :: 0xF2 :: rexOpt (hi d || hi s) false (hi d) false (hi s) ++ [0x0F, 0x38, 0xF1, modrm 3 d s])
    | .s32 => some (0xF2 :: rexOpt (hi d || hi s) false (hi d) false (hi s) ++ [0x0F, 0x38, 0xF1, modrm 3 d s])
    | .s64 => some (0xF2 :: rex true (hi d) false (hi s) :: [0x0F, 0x38, 0xF1, modrm 3 d s])
  | .jmp rel => some (0xE9 :: le 4 rel)
  | .jcc cc rel => some (0x0F :: (0x80 + cc) :: le 4 rel)
  | .call rel => some (0xE8 :: le 4 rel)
  | .callR r => some (rexOpt (hi r) false false false (hi r) ++ [0xFF, modrm 3 2 r])
  | .ret => some [0xC3]
  | .nop => some [0x90]
  | .ud2 => some [0x0F, 0x0B]
  | .syscall => some [0x0F, 0x05]

end X64.Enc
