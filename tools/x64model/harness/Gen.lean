/- Differential test generator: for random and edge-case machine states, run the model
   one step and record what the CPU must do. `runner.c` executes the same bytes natively
   and compares registers, defined flags, the data page, the signal and rip.

   Usage: x64gen OUT PER_FORM FUZZ SEED -/
import machine.lean.X64.Machine
import Enc

open X64

namespace Diff

/-! ## Deterministic randomness (splitmix64) -/

abbrev Gen := StateM UInt64

def next64 : Gen Nat := do
  let s := (← get) + 0x9E3779B97F4A7C15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  pure (z ^^^ (z >>> 31)).toNat

def below (n : Nat) : Gen Nat := return (← next64) % n
def pick {α : Type} [Inhabited α] (a : Array α) : Gen α := return a[(← below a.size)]!

def edges : Array Nat := #[0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256,
  0x7FFF, 0x8000, 0xFFFF, 0x10000, 0x7FFFFFFE, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF,
  0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0x8000000000000001, 0xFFFFFFFF00000000,
  0xFFFFFFFF80000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF, 0x0123456789ABCDEF]

def value : Gen Nat := do
  match ← below 12 with
  | 0 | 1 | 2 | 3 | 4 => pick edges
  | 5 => below 256
  | 6 => return (← next64) % two32
  | 7 => return two64 - 1 - (← below 200)
  | 8 => return 2 ^ (← below 64)
  | _ => next64

def anyReg : Gen Nat := below 16
def sz3264 : Gen Sz := return (if (← below 2) = 0 then Sz.s32 else Sz.s64)
def sz4 : Gen Sz := pick #[Sz.s8, Sz.s16, Sz.s32, Sz.s64]
instance : Inhabited Sz := ⟨.s64⟩

/-! ## Memory layout shared with `runner.c` -/

def codeBase : Nat := 0x10000000
def codeOff : Nat := 0x800
def instrAddr : Nat := codeBase + codeOff
def dataBase : Nat := 0x20000000
def roBase : Nat := 0x30000000
def pageSize : Nat := 4096
def roByte (i : Nat) : Nat := (i * 7 + 3) % 256
def winLen : Nat := 64

structure Case where
  code : List Nat
  regs : Array Nat
  eflags : Nat
  winOff : Nat
  win : Array Nat
  tag : Nat

def inPage (base a : Nat) : Bool := base ≤ a && a < base + pageSize

def memOf (c : Case) : Mem :=
  { val := fun a =>
      if inPage codeBase a then
        let off := a - codeBase
        if codeOff ≤ off ∧ off < codeOff + c.code.length then c.code.getD (off - codeOff) 0 else 0xCC
      else if inPage dataBase a then
        let off := a - dataBase
        if c.winOff ≤ off ∧ off < c.winOff + winLen then c.win.getD (off - c.winOff) 0 else 0
      else if inPage roBase a then roByte (a - roBase)
      else 0
    perm := fun a =>
      if inPage codeBase a then .rx
      else if inPage dataBase a then .rw
      else if inPage roBase a then .r
      else .none }

def bit (e i : Nat) : Bool := e / 2 ^ i % 2 == 1

def flagsOf (e : Nat) : Flags :=
  { cf := some (bit e 0), pf := some (bit e 2), zf := some (bit e 6), sf := some (bit e 7),
    of_ := some (bit e 11) }

def flagBits (f : Flags) : Nat × Nat :=
  [(f.cf, 0x1), (f.pf, 0x4), (f.zf, 0x40), (f.sf, 0x80), (f.of_, 0x800)].foldl
    (fun (acc : Nat × Nat) p =>
      match p.1 with
      | some b => (acc.1 + (if b then p.2 else 0), acc.2 + p.2)
      | none => acc)
    (0, 0)

structure Exp where
  sig : Nat
  rip : Nat
  regs : Array Nat
  flagsVal : Nat
  flagsMask : Nat
  writes : Array (Nat × Nat)

def oracle : Oracle := { write := fun _ _ _ => 0, r11 := fun _ => 0 }

/-- Signal classes: 4 SIGILL, 5 SIGTRAP, 8 SIGFPE, 100 memory fault (SIGSEGV or SIGBUS). -/
def expect (c : Case) : Option Exp := do
  let (i, len) ← decode c.code
  if len != c.code.length then none
  let isSyscall := match i with | .syscall => true | _ => false
  if isSyscall then none
  let s : State :=
    { regs := c.regs.toList, flags := flagsOf c.eflags, rip := instrAddr, mem := memOf c,
      status := .running, trace := [], retSlot := c.regs[4]! }
  let s' := step oracle s
  let (sig, rip) ← match s'.status with
    | .running | .returned => -- a `ret` here pops the slot: compare where it goes
      let r := s'.rip
      if instrAddr ≤ r ∧ r < instrAddr + len then none
      else if inPage codeBase r then some (5, r + 1)
      else if r < 0x10000 || inPage dataBase r || inPage roBase r then some (100, r)
      else none
    | .trapped => some (4, s'.rip)
    | .fault =>
      match i with
      | .div1 _ _ | .idiv1 _ _ => some (8, instrAddr)
      | .jmp _ | .jcc _ _ | .call _ | .callR _ | .ret => some (100, instrAddr)
      | _ => some (100, instrAddr)
    | _ => none
  let rsp := c.regs[4]!
  let ea : List Nat := match i with
    | .store _ b d _ => [(c.regs[b]! + d) % two64]
    | .probe => [rsp]
    | _ => []
  let cands := (List.range 16).map (fun k => (rsp + two64 - 8 + k) % two64)
    ++ ea.flatMap (fun a => (List.range 8).map (fun k => a + k))
  let m0 := s.mem
  let writes := cands.eraseDups.filterMap (fun a =>
    if inPage dataBase a && s'.mem.val a % 256 != m0.val a % 256
    then some (a, s'.mem.val a % 256) else none)
  let (fv, fm) := flagBits s'.flags
  some { sig, rip, regs := s'.regs.toArray, flagsVal := fv, flagsMask := fm,
         writes := writes.toArray }

/-! ## Case generation -/

def randRegs : Gen (Array Nat) := do
  let mut a := #[]
  for _ in [0:16] do a := a.push (← value)
  return a

def randWin : Gen (Array Nat) := do
  let mut a := #[]
  for _ in [0:winLen] do a := a.push ((← next64) % 256)
  return a

def randWinOff : Gen Nat := do
  match ← below 10 with
  | 0 => return 0
  | 1 => return pageSize - winLen
  | _ => return 8 * (← below ((pageSize - winLen) / 8))

def randBase (tag : Nat) : Gen Case := do
  let regs ← randRegs
  let e ← next64
  let eflags := e % 2 + (e / 2 % 2) * 4 + (e / 4 % 2) * 0x10 + (e / 8 % 2) * 0x40
    + (e / 16 % 2) * 0x80 + (e / 32 % 2) * 0x800
  return { code := [], regs, eflags, winOff := ← randWinOff, win := ← randWin, tag }

/-- An effective address to aim a memory operand at. -/
def memAddr (winOff : Nat) : Gen Nat := do
  match ← below 40 with
  | 0 => return dataBase + 4096 - (← below 12)
  | 1 => return dataBase - (← below 12)
  | 2 => return roBase + (← below 4096)
  | 3 => return codeBase + codeOff + (← below 16)
  | 4 => return (← below 0x10000)
  | 5 => next64
  | 6 => return two64 - (← below 16)
  | 7 | 8 | 9 | 10 => return dataBase + (← below 4096)
  | _ => return dataBase + winOff + (← below (winLen - 8))

def randDisp : Gen Nat := do
  match ← below 8 with
  | 0 => return 0
  | 1 => return imm8s (← below 256)
  | 2 => pick #[1, 8, 127, two64 - 1, two64 - 8, two64 - 128]
  | 3 => pick #[128, 129, 1000, two64 - 129, two64 - 1000]
  | 4 => return imm32s (← below two32)
  | _ => return 8 * (← below 8)

/-- A branch target outside the instruction: mostly in the code page. -/
def randTarget : Gen Nat := do
  match ← below 10 with
  | 0 => return 0x1000 + (← below 0x1000)
  | 1 => return codeBase + (← below 4096)
  | _ =>
    let k ← below 64
    if (← below 2) = 0 then return instrAddr + 16 + k else return instrAddr - 1 - k

def relTo (next target : Nat) : Nat := (target + two64 - next) % two64

def setReg (c : Case) (r v : Nat) : Case := { c with regs := c.regs.set! r v }

/-- Write 8 little-endian bytes of `v` into the window at data address `a` if they fit. -/
def pokeWin (c : Case) (a v : Nat) : Case :=
  if dataBase + c.winOff ≤ a ∧ a + 8 ≤ dataBase + c.winOff + winLen then
    let off := a - (dataBase + c.winOff)
    { c with win := (List.range 8).foldl (fun w k => w.set! (off + k) (v / 256 ^ k % 256)) c.win }
  else c

def withCode (c : Case) (i : Instr) : Option Case :=
  (Enc.encode i).map (fun bs => { c with code := bs })

def numForms : Nat := 57

def formName (t : Nat) : String :=
  #["push", "pop", "mov", "mov-imm32", "movabs", "add", "or", "and", "sub", "xor", "cmp", "test",
    "add-imm", "sub-imm", "cmp-imm", "probe", "imul", "not", "mul", "div", "idiv", "cdq/cqo",
    "shl-imm", "shr-imm", "sar-imm", "shl-cl", "shr-cl", "sar-cl", "setcc", "movzx8", "cmovcc",
    "lea-rip", "lea-sib", "load8", "load16", "load32", "load64", "store8", "store16", "store32",
    "store64", "lzcnt", "tzcnt", "popcnt", "bswap", "crc32b", "crc32w", "crc32d", "crc32q",
    "jmp", "jcc32", "jcc8", "call", "call-reg", "ret", "nop", "ud2"].getD t "fuzz"

/-- A value near a carry, borrow or sign boundary of size `w`. -/
def nearEdge (w : Sz) : Gen Nat := do
  let t ← pick #[0, w.half, w.mod - 1, w.mod, two32, two64 / 2, two64 - 1]
  return (t + two64 + (← below 5) - 2) % two64

/-- Operands whose sum (0), difference (1) or product (2) lands near a boundary. -/
def edgePair (kind : Nat) (w : Sz) : Gen (Nat × Nat) := do
  let a ← value
  match kind with
  | 0 => return (a, (two64 + (← nearEdge w) - a) % two64)
  | 1 => return (a, (two64 + a - (← nearEdge w)) % two64)
  | _ => do
    let k ← below w.bits
    let j ← if (← below 4) = 0 then pure (w.bits - k) else pure (w.bits - 1 - k)
    let x := 2 ^ k + (← below 4) / 3
    let y := 2 ^ j - (← below 4) / 3
    let x ← if (← below 2) = 0 then pure (negS w x) else pure x
    let y ← if (← below 2) = 0 then pure (negS w y) else pure y
    return (x, y)

def genForm (t : Nat) : Gen (Option Case) := do
  let c ← randBase t
  let d ← anyReg
  let s ← anyReg
  let w ← sz3264
  let c ← if (← below 4) = 0 then pure (setReg c s c.regs[d]!) else pure c
  let kind : Option Nat := match t with
    | 5 => some 0
    | 8 | 10 => some 1
    | 16 | 18 => some 2
    | _ => none
  let c ← match kind with
    | some k =>
      if (← below 3) = 0 then do
        let (a, b) ← edgePair k w
        pure (setReg (setReg c s b) (if t = 18 then 0 else d) a)
      else pure c
    | none => pure c
  let stackRsp : Gen Nat := do
    match ← below 8 with
    | 0 => return dataBase + (← below 16)
    | 1 => return dataBase + 4096 - (← below 16)
    | 2 => return (← value)
    | _ => return dataBase + c.winOff + 8 + (← below 48)
  let alu (op : AluOp) : Gen (Option Case) := do
    let d' ← if (← below 8) = 0 then pure s else pure d
    return withCode c (.aluRR op w d' s)
  let aluI (op : AluOp) : Gen (Option Case) := do
    let imm ← if (← below 2) = 0 then pure (imm8s (← below 256)) else pure (imm32s (← below two32))
    let c ← if (← below 3) = 0 then do
        let t ← nearEdge w
        pure (setReg c d (if op = .add then (t + two64 - imm) % two64 else (t + imm) % two64))
      else pure c
    return withCode c (.aluRI op w d imm)
  let mem (load : Bool) (sz : Sz) : Gen (Option Case) := do
    let base ← anyReg
    let disp ← randDisp
    let ea ← memAddr c.winOff
    let c := setReg c base ((ea + two64 - disp) % two64)
    if load then return withCode c (.load sz d base disp)
    else return withCode c (.store sz base disp s)
  let shI (op : ShOp) : Gen (Option Case) := do
    let n ← if (← below 2) = 0 then pure (← pick #[0, 1, 2, 31, 32, 33, 63, 64, 65, 127, 255])
            else pure (← below 256)
    return withCode c (.shiftI op w d n)
  let shC (op : ShOp) : Gen (Option Case) := do
    let c ← if (← below 2) = 0 then
      pure (setReg c 1 (← pick #[0, 1, 2, 31, 32, 33, 63, 64, 65, 255, 256])) else pure c
    return withCode c (.shiftCl op w d)
  let divi (signed : Bool) : Gen (Option Case) := do
    let rax := c.regs[0]!
    let hi ← match ← below 6 with
      | 0 | 1 => pure 0
      | 2 => pure (if msb w rax then two64 - 1 else 0)
      | 3 => below 4
      | 4 => pure (two64 - 1 - (← below 4))
      | _ => value
    let c := setReg c 2 hi
    let c ← if s ≠ 0 ∧ s ≠ 2 ∧ (← below 3) = 0 then
      pure (setReg c s (← pick #[0, 1, 2, two64 - 1, two32 - 1, 3])) else pure c
    -- a quotient near the overflow boundary
    let c ← if s ≠ 0 ∧ s ≠ 2 ∧ (← below 3) = 0 then do
        let dv ← value
        let dv := if dv % w.mod = 0 then 1 else dv
        let q ← nearEdge w
        let big := w.mod * w.mod
        let ext (x : Nat) := if signed && msb w x then big - negS w x else x % w.mod
        let n := (ext q * ext dv + (← below 4) / 3) % big
        pure (setReg (setReg (setReg c s dv) 0 (n % w.mod)) 2 (n / w.mod))
      else pure c
    return withCode c (if signed then .idiv1 w s else .div1 w s)
  let cnt (op : CntOp) : Gen (Option Case) := return withCode c (.bitCnt op w d s)
  let crc (sz : Sz) : Gen (Option Case) := return withCode c (.crc32 sz d s)
  let branch (mk : Nat → Instr) (len : Nat) : Gen (Option Case) := do
    let tgt ← randTarget
    return withCode c (mk (relTo (instrAddr + len) tgt))
  match t with
  | 0 =>
    let c := setReg c 4 (← stackRsp)
    return withCode c (.push s)
  | 1 =>
    let c := setReg c 4 (← stackRsp)
    return withCode c (.pop d)
  | 2 => return withCode c (.movRR w d s)
  | 3 => return withCode c (.movRI .s32 d (← below two32))
  | 4 => return withCode c (.movRI .s64 d (← value))
  | 5 => alu .add
  | 6 => alu .or_
  | 7 => alu .and_
  | 8 => alu .sub
  | 9 => alu .xor
  | 10 => alu .cmp
  | 11 => alu .test_
  | 12 => aluI .add
  | 13 => aluI .sub
  | 14 => aluI .cmp
  | 15 =>
    let c := setReg c 4 (← stackRsp)
    return withCode c .probe
  | 16 => return withCode c (.imul w d s)
  | 17 => return withCode c (.not_ w d)
  | 18 => return withCode c (.mul1 w s)
  | 19 => divi false
  | 20 => divi true
  | 21 => return withCode c (.cdqCqo w)
  | 22 => shI .shl
  | 23 => shI .shr
  | 24 => shI .sar
  | 25 => shC .shl
  | 26 => shC .shr
  | 27 => shC .sar
  | 28 => return withCode c (.setcc (← below 16) d)
  | 29 => return withCode c (.movzxB d s)
  | 30 => return withCode c (.cmovcc (← below 16) w d s)
  | 31 => return withCode c (.leaRip d (← randDisp))
  | 32 =>
    let idx ← pick #[0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    return withCode c (.leaSib d s idx (← below 4) (← randDisp))
  | 33 => mem true .s8
  | 34 => mem true .s16
  | 35 => mem true .s32
  | 36 => mem true .s64
  | 37 => mem false .s8
  | 38 => mem false .s16
  | 39 => mem false .s32
  | 40 => mem false .s64
  | 41 => cnt .lzcnt
  | 42 => cnt .tzcnt
  | 43 => cnt .popcnt
  | 44 => return withCode c (.bswap w d)
  | 45 => crc .s8
  | 46 => crc .s16
  | 47 => crc .s32
  | 48 => crc .s64
  | 49 => branch .jmp 5
  | 50 => do
    let cc ← below 16
    branch (.jcc cc) 6
  | 51 => do
    let cc ← below 16
    let k ← below 120
    let rel := if (← below 2) = 0 then k else two64 - 3 - k
    return some { c with code := Enc.jcc8 cc rel }
  | 52 => do
    let c := setReg c 4 (← stackRsp)
    let tgt ← randTarget
    return withCode c (.call (relTo (instrAddr + 5) tgt))
  | 53 => do
    let c := setReg c 4 (← stackRsp)
    let r ← anyReg
    let c := setReg c r (← randTarget)
    return withCode c (.callR r)
  | 54 => do
    let rsp ← stackRsp
    let c := setReg c 4 rsp
    let tgt ← if (← below 4) = 0 then pure 0 else randTarget
    return withCode (pokeWin c rsp tgt) .ret
  | 55 => return withCode c .nop
  | 56 => return withCode c .ud2
  | _ => return none

/-! ## Decoder fuzzing: random bytes; whatever `decode` accepts must behave like the CPU -/

def opcodes1 : Array Nat := #[0x01, 0x09, 0x21, 0x29, 0x31, 0x39, 0x85, 0x88, 0x89, 0x8A, 0x8B, 0x8D,
  0x83, 0x81, 0x0F, 0x0F, 0x0F, 0x0F, 0x50, 0x54, 0x58, 0x5C, 0x70, 0x75, 0x7F, 0x90, 0x99, 0xB8,
  0xBC, 0xBF, 0xC1, 0xC3, 0xD3, 0xE8, 0xE9, 0xF7, 0xF7, 0xFF]
def opcodes2 : Array Nat := #[0x0B, 0x80, 0x84, 0x8F, 0x90, 0x94, 0x9F, 0xB6, 0xAF, 0x40, 0x45, 0x4F,
  0xC8, 0xCF, 0x38, 0x38, 0xBD, 0xBC, 0xB8, 0x05]

def fuzzBytes : Gen (List Nat) := do
  let pre ← pick #[[], [], [], [], [], [0x66], [0xF2], [0xF3], [0x66, 0xF2], [0x40]]
  let rex ← if (← below 2) = 0 then pure [0x40 + (← below 16)] else pure []
  let op ← if (← below 20) = 0 then pure (← below 256) else pick opcodes1
  let ops ← if op = 0x0F then do
      let o2 ← if (← below 20) = 0 then pure (← below 256) else pick opcodes2
      if o2 = 0x38 then pure [op, o2, 0xF0 + (← below 2)] else pure [op, o2]
    else pure [op]
  let mut tail : List Nat := []
  for k in [0:10] do
    let b ← match ← below 8 with
      | 0 => pure 0
      | 1 => pure 0xFF
      | 2 => pure 0x24
      | 3 => below 8
      | _ => below 256
    let b ← if k = 0 ∧ (← below 2) = 0 then pure (0xC0 + (← below 64)) else pure b
    tail := tail ++ [b]
  return pre ++ rex ++ ops ++ tail

def genFuzz : Gen (Option Case) := do
  let c ← randBase numForms
  let bs ← fuzzBytes
  let some (i, len) := decode bs | return none
  let c := { c with code := bs.take len }
  -- aim memory operands and branch targets at test memory
  let c ← match i with
    | .load _ _ base disp | .store _ base disp _ => do
      let ea ← memAddr c.winOff
      pure (setReg c base ((ea + two64 - disp) % two64))
    | .push _ | .pop _ | .probe => do pure (setReg c 4 (dataBase + c.winOff + 8 + (← below 48)))
    | .ret => do
      let rsp := dataBase + c.winOff + 8 + (← below 48)
      let tgt ← randTarget
      pure (pokeWin (setReg c 4 rsp) rsp tgt)
    | .call _ => do pure (setReg c 4 (dataBase + c.winOff + 8 + (← below 48)))
    | .callR r => do
      let c := setReg c 4 (dataBase + c.winOff + 8 + (← below 48))
      pure (setReg c r (← randTarget))
    | _ => pure c
  return some c

/-! ## Output -/

def pushLE (b : ByteArray) (n v : Nat) : ByteArray :=
  (List.range n).foldl (fun b k => b.push (UInt8.ofNat (v / 256 ^ k % 256))) b

def record (c : Case) (e : Exp) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 400
  b := pushLE b 2 c.tag
  b := pushLE b 1 c.code.length
  for k in [0:15] do b := pushLE b 1 (c.code.getD k 0)
  for r in c.regs do b := pushLE b 8 r
  b := pushLE b 4 c.eflags
  b := pushLE b 2 c.winOff
  for x in c.win do b := pushLE b 1 x
  b := pushLE b 4 e.sig
  b := pushLE b 8 e.rip
  for r in e.regs do b := pushLE b 8 r
  b := pushLE b 4 e.flagsVal
  b := pushLE b 4 e.flagsMask
  b := pushLE b 1 e.writes.size
  for (a, v) in e.writes do
    b := pushLE b 8 a
    b := pushLE b 1 v
  return b

end Diff

open Diff in
def main (args : List String) : IO UInt32 := do
  let [out, perForm, fuzz, seed] := args
    | IO.eprintln "usage: x64gen OUT PER_FORM FUZZ SEED"; return 2
  let some perForm := perForm.toNat? | return 2
  let some fuzz := fuzz.toNat? | return 2
  let some seed := seed.toNat? | return 2
  let h ← IO.FS.Handle.mk out .write
  h.write (pushLE (pushLE ByteArray.empty 4 0x44343658) 4 0)
  let mut st : UInt64 := UInt64.ofNat seed
  let mut total := 0
  let mut perTag : Array Nat := Array.replicate (numForms + 1) 0
  let mut perSig : Array Nat := Array.replicate 101 0
  let mut mismatchDecode : Nat := 0
  for t in [0:numForms] do
    for _ in [0:perForm] do
      let (c?, st') := (genForm t).run st
      st := st'
      let some c := c? | continue
      -- the encoder's bytes must decode to something of exactly that length
      match decode c.code with
      | some (_, len) => if len != c.code.length then mismatchDecode := mismatchDecode + 1
      | none =>
        mismatchDecode := mismatchDecode + 1
        if mismatchDecode < 10 then IO.eprintln s!"decoder rejects {formName t}: {c.code}"
      let some e := expect c | continue
      h.write (record c e)
      total := total + 1
      perTag := perTag.modify t (· + 1)
      perSig := perSig.modify e.sig (· + 1)
  let mut accepted := 0
  let mut tries := 0
  while accepted < fuzz && tries < 100 * fuzz do
    tries := tries + 1
    let (c?, st') := genFuzz.run st
    st := st'
    let some c := c? | continue
    let some e := expect c | continue
    h.write (record c e)
    total := total + 1
    accepted := accepted + 1
    perTag := perTag.modify numForms (· + 1)
    perSig := perSig.modify e.sig (· + 1)
  h.flush
  IO.println s!"cases={total} fuzz={accepted}/{tries} decoder-rejects={mismatchDecode}"
  IO.println s!"by signal: SIGILL={perSig[4]!} SIGTRAP={perSig[5]!} SIGFPE={perSig[8]!} memfault={perSig[100]!}"
  let low := (List.range (numForms + 1)).filter (fun t => perTag[t]! < perForm / 4)
  IO.println s!"forms with few cases: {low.map (fun t => (formName t, perTag[t]!))}"
  return (if mismatchDecode = 0 then 0 else 1)
