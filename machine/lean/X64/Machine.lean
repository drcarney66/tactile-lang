/- Concrete x86_64 user-mode machine over bytes.

   Memory is byte-addressed with per-byte permissions (the loader builds it from
   segments plus a stack with a guard). Faults (#PF, #DE) and `ud2` end the run;
   anything outside the decoded subset, or a read of an undefined flag, is `stuck`.
   Syscall results come from an oracle that the theorems quantify over. -/
import machine.lean.X64.Decode

namespace X64

inductive Perm where
  | none | r | rw | rx
  /-- Stack guard: touching it is resource exhaustion, not a safety violation. -/
  | guard
  deriving DecidableEq, Repr, Inhabited

@[inline] def Perm.readable : Perm → Bool
  | .r | .rw | .rx => true
  | _ => false

@[inline] def Perm.writable : Perm → Bool
  | .rw => true
  | _ => false

inductive Status where
  | running
  /-- `exit` / `exit_group` with the low byte of `rdi`. -/
  | exited (code : Nat)
  /-- `ret` took its address from `State.retSlot` or above: control has left the function
      that was entered, and `rip` is where it went. -/
  | returned
  /-- `ud2`; `rip` stays on it so the image's trap table can name it. -/
  | trapped
  | fault
  | exhausted
  | stuck
  deriving DecidableEq, Repr, Inhabited

inductive Event where
  /-- `write(fd, buf, len)` returned `ret`; `bytes` are the bytes accepted. -/
  | write (fd : Nat) (bytes : List Nat) (ret : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Everything the kernel may choose. -/
structure Oracle where
  write : List Event → Nat → List Nat → Nat
  r11 : List Event → Nat

structure Mem where
  val : Nat → Nat
  perm : Nat → Perm

structure State where
  regs : List Nat
  flags : Flags
  rip : Nat
  mem : Mem
  status : Status
  trace : List Event
  /-- where the caller of the function being run pushed its return address. Execution never
      changes it; `ret` reads it to tell that function's return from the returns of the
      calls it makes. -/
  retSlot : Nat

/-! ## Registers -/

@[inline] def State.reg (s : State) (r : Nat) : Nat := s.regs.getD r 0
@[inline] def State.setReg (s : State) (r v : Nat) : State := { s with regs := s.regs.set r v }

/-- x86 partial-register rules: 32-bit writes zero the upper half, 8 and 16-bit writes
    keep the upper bits. -/
@[inline] def mergeW (w : Sz) (old v : Nat) : Nat :=
  match w with
  | .s64 => v % two64
  | .s32 => v % two32
  | .s16 => old - old % 65536 + v % 65536
  | .s8 => old - old % 256 + v % 256

@[inline] def State.setW (s : State) (w : Sz) (r v : Nat) : State :=
  s.setReg r (mergeW w (s.reg r) v)

/-! Address arithmetic keeps the literal as the first operand of `Nat.add`: a kernel that
    reduces `x + 18446744073709551608` with `x` a variable recurses on the literal. -/

/-! ## Memory -/

/-- `none` if all `n` bytes from `a` pass `ok`, else how the access fails. -/
def accessFail (m : Mem) (ok : Perm → Bool) (a : Nat) : Nat → Option Status
  | 0 => none
  | n + 1 =>
    let p := m.perm a
    bif ok p then accessFail m ok (a + 1) n
    else some (match p with | .guard => .exhausted | _ => .fault)

/-- Accesses never wrap around the address space. -/
@[inline] def checkAccess (m : Mem) (ok : Perm → Bool) (a n : Nat) : Option Status :=
  bif Nat.ble (a + n) two64 then accessFail m ok a n else some .fault

def loadLE (m : Mem) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => m.val a % 256 + 256 * loadLE m (a + 1) n

@[inline] def Mem.set (m : Mem) (a v : Nat) : Mem :=
  { m with val := fun x => bif Nat.beq x a then v else m.val x }

def storeLE (m : Mem) (a v : Nat) : Nat → Mem
  | 0 => m
  | n + 1 => storeLE (m.set a (v % 256)) (a + 1) (v / 256) n

/-- The bytes `[a, a+n)`. -/
def readBytes (m : Mem) (a : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => m.val a % 256 :: readBytes m (a + 1) n

/-- Up to `n` instruction bytes: fetch stops at the first non-executable byte. -/
def fetchBytes (m : Mem) (a : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    match m.perm a with
    | .rx => m.val a % 256 :: fetchBytes m (a + 1) n
    | _ => []

/-! ## Instruction semantics -/

namespace Exec

@[inline] def adv (next : Nat) (s : State) : State := { s with rip := next }
@[inline] def halt (st : Status) (s : State) : State := { s with status := st }
@[inline] def relTarget (next rel : Nat) : Nat := (rel + next) % two64

/-- Two-operand ALU result: (value, flags, whether the destination is written). -/
def aluRes (op : AluOp) (w : Sz) (a b : Nat) : Nat × Flags × Bool :=
  match op with
  | .add => let r := addF w a b; (r.1, r.2, true)
  | .sub => let r := subF w a b; (r.1, r.2, true)
  | .cmp => let r := subF w a b; (r.1, r.2, false)
  | .and_ => let r := logicF w (Nat.land (a % w.mod) (b % w.mod)); (r.1, r.2, true)
  | .or_ => let r := logicF w (Nat.lor (a % w.mod) (b % w.mod)); (r.1, r.2, true)
  | .xor => let r := logicF w (Nat.xor (a % w.mod) (b % w.mod)); (r.1, r.2, true)
  | .test_ => let r := logicF w (Nat.land (a % w.mod) (b % w.mod)); (r.1, r.2, false)

def alu (op : AluOp) (w : Sz) (dst : Nat) (b next : Nat) (s : State) : State :=
  let r := aluRes op w (s.reg dst) b
  let s := bif r.2.2 then s.setW w dst r.1 else s
  adv next { s with flags := r.2.1 }

def shift (op : ShOp) (w : Sz) (r cnt next : Nat) (s : State) : State :=
  let c := cnt % (match w with | .s64 => 64 | _ => 32)
  let res := match op with
    | .shl => shlF w (s.reg r) c s.flags
    | .shr => shrF w (s.reg r) c s.flags
    | .sar => sarF w (s.reg r) c s.flags
  adv next { s.setW w r res.1 with flags := res.2 }

def bitCnt (op : CntOp) (w : Sz) (dst src next : Nat) (s : State) : State :=
  let x := s.reg src % w.mod
  match op with
  | .popcnt =>
    adv next { s.setW w dst (popcntAux x w.bits) with
      flags := { cf := some false, pf := some false, zf := some (Nat.beq x 0),
                 sf := some false, of_ := some false } }
  | .lzcnt =>
    let n := lzcntAux x w.bits
    adv next { s.setW w dst n with
      flags := { cf := some (Nat.beq x 0), pf := none, zf := some (Nat.beq n 0),
                 sf := none, of_ := none } }
  | .tzcnt =>
    let n := tzcntAux x w.bits
    adv next { s.setW w dst n with
      flags := { cf := some (Nat.beq x 0), pf := none, zf := some (Nat.beq n 0),
                 sf := none, of_ := none } }

def divide (signed : Bool) (w : Sz) (src next : Nat) (s : State) : State :=
  let res := bif signed then divS w (s.reg 2) (s.reg 0) (s.reg src)
             else divU w (s.reg 2) (s.reg 0) (s.reg src)
  match res with
  | some (q, r) => adv next { (s.setW w 0 q).setW w 2 r with flags := Flags.undef }
  | none => halt .fault s

def loadOp (w : Sz) (dst addr next : Nat) (s : State) : State :=
  match checkAccess s.mem Perm.readable addr w.bytes with
  | some st => halt st s
  | none => adv next (s.setW w dst (loadLE s.mem addr w.bytes))

def storeOp (w : Sz) (addr v next : Nat) (s : State) : State :=
  match checkAccess s.mem Perm.writable addr w.bytes with
  | some st => halt st s
  | none => adv next { s with mem := storeLE s.mem addr v w.bytes }

/-- `push v` then continue at `rip'`. -/
def pushVal (v rip' : Nat) (s : State) : State :=
  let a := ((two64 - 8) + s.reg 4) % two64
  match checkAccess s.mem Perm.writable a 8 with
  | some st => halt st s
  | none => { s.setReg 4 a with mem := storeLE s.mem a v 8, rip := rip' }

def pop (r next : Nat) (s : State) : State :=
  let a := s.reg 4
  match checkAccess s.mem Perm.readable a 8 with
  | some st => halt st s
  | none =>
    let v := loadLE s.mem a 8
    adv next ((s.setReg 4 ((a + 8) % two64)).setReg r v)

/-- `ret` jumps to whatever address is at `rsp`. Taking it from `retSlot` or above also ends
    the run: control is then back in the caller. -/
def ret (s : State) : State :=
  let a := s.reg 4
  match checkAccess s.mem Perm.readable a 8 with
  | some st => halt st s
  | none =>
    let v := loadLE s.mem a 8
    let s := { s.setReg 4 ((a + 8) % two64) with rip := v }
    bif Nat.ble s.retSlot a then halt .returned s else s

/-- Linux x86_64 `syscall`: number in rax, arguments in rdi rsi rdx; rcx and r11 are
    clobbered. Flags are restored by the kernel; they are treated as undefined here. -/
def sys (o : Oracle) (next : Nat) (s : State) : State :=
  let num := s.reg 0
  bif Nat.beq num 60 || Nat.beq num 231 then halt (.exited (s.reg 7 % 256)) s
  else bif Nat.beq num 1 then
    let fd := s.reg 7
    let buf := s.reg 6
    let len := s.reg 2
    match checkAccess s.mem Perm.readable buf len with
    | some _ => halt .stuck s  -- the kernel would return EFAULT; not modelled
    | none =>
      let bytes := readBytes s.mem buf len
      let raw := o.write s.trace fd bytes % two64
      -- the contract: a count of at most `len`, or `-errno`
      let ret := bif Nat.ble raw len || Nat.ble (two64 - 4095) raw then raw else len
      let done := bif Nat.ble ret len then bytes.take ret else []
      let s' := ((s.setReg 1 next).setReg 11 (o.r11 s.trace % two64)).setReg 0 ret
      adv next { s' with flags := Flags.undef, trace := s.trace ++ [.write fd done ret] }
  else halt .stuck s

end Exec

open Exec in
/-- Execute a decoded instruction whose successor address is `next`. -/
def exec (o : Oracle) (i : Instr) (next : Nat) (s : State) : State :=
  match i with
  | .push r => pushVal (s.reg r) next s
  | .pop r => pop r next s
  | .movRR w dst src => adv next (s.setW w dst (s.reg src))
  | .movRI w dst imm => adv next (s.setW w dst imm)
  | .aluRR op w dst src => alu op w dst (s.reg src) next s
  | .aluRI op w dst imm => alu op w dst imm next s
  | .probe =>
    let a := s.reg 4
    match checkAccess s.mem Perm.writable a 8 with
    | some st => halt st s
    | none =>
      let v := loadLE s.mem a 8
      adv next { s with mem := storeLE s.mem a v 8, flags := (logicF .s64 v).2 }
  | .imul w dst src =>
    let r := imulF w (s.reg dst) (s.reg src)
    adv next { s.setW w dst r.1 with flags := r.2 }
  | .not_ w r => adv next (s.setW w r (w.mod - 1 - s.reg r % w.mod))
  | .mul1 w src =>
    let r := mulF w (s.reg 0) (s.reg src)
    adv next { (s.setW w 0 r.1).setW w 2 r.2.1 with flags := r.2.2 }
  | .div1 w src => divide false w src next s
  | .idiv1 w src => divide true w src next s
  | .cdqCqo w => adv next (s.setW w 2 (bif msb w (s.reg 0) then w.mod - 1 else 0))
  | .shiftI op w r imm => shift op w r imm next s
  | .shiftCl op w r => shift op w r (s.reg 1) next s
  | .setcc cc dst =>
    match s.flags.test cc with
    | some c => adv next (s.setW .s8 dst (bif c then 1 else 0))
    | none => halt .stuck s
  | .movzxB dst src => adv next (s.setW .s32 dst (s.reg src % 256))
  | .cmovcc cc w dst src =>
    match s.flags.test cc with
    | some c => adv next (s.setW w dst (bif c then s.reg src else s.reg dst))
    | none => halt .stuck s
  | .leaRip dst disp => adv next (s.setReg dst (relTarget next disp))
  | .leaSib dst base idx scale disp =>
    adv next (s.setReg dst ((disp + s.reg base + s.reg idx * 2 ^ scale) % two64))
  | .load w dst base disp => loadOp w dst ((disp + s.reg base) % two64) next s
  | .store w base disp src => storeOp w ((disp + s.reg base) % two64) (s.reg src) next s
  | .bitCnt op w dst src => bitCnt op w dst src next s
  | .bswap w r => adv next (s.setW w r (revBytes (s.reg r % w.mod) w.bytes 0))
  | .crc32 w dst src =>
    adv next (s.setW .s32 dst (crcBytes w.bytes (s.reg src % w.mod) (s.reg dst % two32)))
  | .jmp rel => { s with rip := relTarget next rel }
  | .jcc cc rel =>
    match s.flags.test cc with
    | some true => { s with rip := relTarget next rel }
    | some false => adv next s
    | none => halt .stuck s
  | .call rel => pushVal next (relTarget next rel) s
  | .callR r => pushVal next (s.reg r) s
  | .ret => ret s
  | .nop => adv next s
  | .ud2 => halt .trapped s
  | .syscall => sys o next s

/-- One step: fetch at `rip`, decode, execute. Terminal states do not move. -/
def step (o : Oracle) (s : State) : State :=
  match s.status with
  | .running =>
    match decode (fetchBytes s.mem s.rip 15) with
    | some (i, len) => exec o i ((s.rip + len) % two64) s
    | none =>
      match s.mem.perm s.rip with
      | .rx => { s with status := .stuck }
      | _ => { s with status := .fault }
  | _ => s

def run (o : Oracle) : Nat → State → State
  | 0, s => s
  | n + 1, s => run o n (step o s)

end X64
