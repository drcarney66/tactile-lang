/- The instructions `machine/x64` (emit.tl, probes.tl, trap.tl) can emit, plus `syscall`.
   Registers are architectural numbers: rax=0 rcx=1 rdx=2 rbx=3 rsp=4 rbp=5 rsi=6 rdi=7,
   r8..r15 = 8..15. Immediates and displacements are stored as 64-bit two's complement. -/
import machine.lean.X64.Basic

namespace X64

inductive AluOp where
  | add | or_ | and_ | sub | xor | cmp | test_
  deriving DecidableEq, Repr, Inhabited

inductive ShOp where
  | shl | shr | sar
  deriving DecidableEq, Repr, Inhabited

inductive CntOp where
  | lzcnt | tzcnt | popcnt
  deriving DecidableEq, Repr, Inhabited

inductive Instr where
  | push (r : Nat)
  | pop (r : Nat)
  | movRR (w : Sz) (dst src : Nat)
  | movRI (w : Sz) (dst imm : Nat)
  | aluRR (op : AluOp) (w : Sz) (dst src : Nat)
  | aluRI (op : AluOp) (w : Sz) (dst imm : Nat)
  /-- `or qword [rsp], 0` (stack probe). -/
  | probe
  | imul (w : Sz) (dst src : Nat)
  | not_ (w : Sz) (r : Nat)
  | mul1 (w : Sz) (src : Nat)
  | div1 (w : Sz) (src : Nat)
  | idiv1 (w : Sz) (src : Nat)
  /-- `cdq` (w = s32) or `cqo` (w = s64). -/
  | cdqCqo (w : Sz)
  | shiftI (op : ShOp) (w : Sz) (r imm : Nat)
  | shiftCl (op : ShOp) (w : Sz) (r : Nat)
  | setcc (cc dst : Nat)
  /-- `movzx r32, r8`. -/
  | movzxB (dst src : Nat)
  | cmovcc (cc : Nat) (w : Sz) (dst src : Nat)
  | leaRip (dst disp : Nat)
  | leaSib (dst base index scale disp : Nat)
  | load (w : Sz) (dst base disp : Nat)
  | store (w : Sz) (base disp src : Nat)
  | bitCnt (op : CntOp) (w : Sz) (dst src : Nat)
  | bswap (w : Sz) (r : Nat)
  /-- `crc32 dst, src` with source size `w`. -/
  | crc32 (w : Sz) (dst src : Nat)
  | jmp (rel : Nat)
  | jcc (cc rel : Nat)
  | call (rel : Nat)
  | callR (r : Nat)
  | ret
  | nop
  | ud2
  | syscall
  deriving DecidableEq, Repr, Inhabited

end X64
