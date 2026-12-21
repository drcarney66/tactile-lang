/- Loader: an image is a list of segments plus a stack with a guard below it.  A segment's
   bytes are followed by zeros up to `memsz` (bss).  Page rounding is not modelled: the
   model faults where the kernel would leave the rest of a page accessible. -/
import machine.lean.X64.Machine

namespace X64

structure Segment where
  vaddr : Nat
  memsz : Nat
  bytes : List Nat
  perm : Perm

structure Image where
  segs : List Segment
  entry : Nat
  /-- `rsp` at entry -/
  sp : Nat
  /-- bytes mapped read-write below `sp` -/
  stack : Nat
  guard : Nat

def Segment.has (g : Segment) (a : Nat) : Bool :=
  Nat.ble g.vaddr a && Nat.blt a (g.vaddr + g.memsz)

/-- The first segment holding `a`. -/
def segAt : List Segment → Nat → Option Segment
  | [], _ => none
  | g :: gs, a => bif g.has a then some g else segAt gs a

def Image.permAt (img : Image) (a : Nat) : Perm :=
  match segAt img.segs a with
  | some g => g.perm
  | none =>
    bif Nat.ble (img.sp - img.stack) a && Nat.blt a (img.sp + 8) then .rw
    else bif Nat.ble (img.sp - img.stack - img.guard) a && Nat.blt a (img.sp - img.stack)
      then .guard
    else .none

def Image.valAt (img : Image) (a : Nat) : Nat :=
  match segAt img.segs a with
  | some g => g.bytes.getD (a - g.vaddr) 0
  | none => 0

def Image.mem (img : Image) : Mem := ⟨img.valAt, img.permAt⟩

/-- The state at entry: `regs` as given (junk included) except `rsp`; flags unknown. The
    caller's return address is the word at `sp`: zero, as the stack is. -/
def Image.start (img : Image) (regs : List Nat) : State :=
  { regs := regs.set 4 img.sp, flags := Flags.undef, rip := img.entry, mem := img.mem,
    status := .running, trace := [], retSlot := img.sp }

end X64
