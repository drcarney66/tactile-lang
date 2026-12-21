/- x86_64 user-mode subset: operand sizes, word arithmetic, flags, condition codes.

   Everything here is computable (the differential harness runs it natively) and uses
   only `Nat` operations that the kernels accelerate. A flag is `none` when the
   architecture leaves it undefined; reading such a flag makes the machine stuck.
   AF is not modelled: no accepted instruction reads it. -/

namespace X64

abbrev two64 : Nat := 18446744073709551616
abbrev two32 : Nat := 4294967296

/-- Operand size. -/
inductive Sz where
  | s8 | s16 | s32 | s64
  deriving DecidableEq, Repr, Inhabited

@[inline] def Sz.bits : Sz → Nat
  | .s8 => 8 | .s16 => 16 | .s32 => 32 | .s64 => 64

@[inline] def Sz.mod : Sz → Nat
  | .s8 => 256 | .s16 => 65536 | .s32 => 4294967296 | .s64 => 18446744073709551616

@[inline] def Sz.half : Sz → Nat
  | .s8 => 128 | .s16 => 32768 | .s32 => 2147483648 | .s64 => 9223372036854775808

@[inline] def Sz.bytes : Sz → Nat
  | .s8 => 1 | .s16 => 2 | .s32 => 4 | .s64 => 8

@[inline] def beqB (a b : Bool) : Bool := bif a then b else !b

/-- Most significant bit of `x` at size `s`. -/
@[inline] def msb (s : Sz) (x : Nat) : Bool := Nat.ble s.half (x % s.mod)

/-- Two's complement negation at size `s`. -/
@[inline] def negS (s : Sz) (x : Nat) : Nat := (s.mod - x % s.mod) % s.mod

/-- Magnitude of `x` read as a signed value of size `s`. -/
@[inline] def absS (s : Sz) (x : Nat) : Nat := bif msb s x then negS s x else x % s.mod

/-- Sign extension of a size-`s` value to 64 bits. -/
@[inline] def sext (s : Sz) (x : Nat) : Nat :=
  bif msb s x then x % s.mod + (two64 - s.mod) else x % s.mod

/-- Even parity of the low byte (the x86 PF definition). -/
@[inline] def parity (x : Nat) : Bool :=
  let v := x % 256
  let v := Nat.xor v (Nat.shiftRight v 4)
  let v := Nat.xor v (Nat.shiftRight v 2)
  let v := Nat.xor v (Nat.shiftRight v 1)
  Nat.beq (v % 2) 0

/-! ## Flags -/

structure Flags where
  cf  : Option Bool
  pf  : Option Bool
  zf  : Option Bool
  sf  : Option Bool
  of_ : Option Bool
  deriving DecidableEq, Repr, Inhabited

@[inline] def Flags.undef : Flags := ⟨none, none, none, none, none⟩

@[inline] def opt2 (f : Bool → Bool → Bool) : Option Bool → Option Bool → Option Bool
  | some a, some b => some (f a b)
  | _, _ => none

/-- Value of condition code `cc` (the low nibble of `jcc`/`setcc`/`cmovcc`). -/
def Flags.test (f : Flags) (cc : Nat) : Option Bool :=
  let base : Option Bool :=
    match cc / 2 with
    | 0 => f.of_
    | 1 => f.cf
    | 2 => f.zf
    | 3 => opt2 (fun c z => c || z) f.cf f.zf
    | 4 => f.sf
    | 5 => f.pf
    | 6 => opt2 (fun s o => s != o) f.sf f.of_
    | _ => opt2 (fun z l => z || l) f.zf (opt2 (fun s o => s != o) f.sf f.of_)
  bif Nat.beq (cc % 2) 0 then base
  else match base with
    | some v => some (!v)
    | none => none

/-- ZF, SF, PF from a result, with the given CF and OF. -/
@[inline] def resFlags (s : Sz) (r : Nat) (cf of_ : Option Bool) : Flags :=
  { cf := cf, pf := some (parity r), zf := some (Nat.beq r 0), sf := some (msb s r), of_ := of_ }

/-! ## Add, subtract, logic -/

@[inline] def addF (s : Sz) (x y : Nat) : Nat × Flags :=
  let a := x % s.mod
  let b := y % s.mod
  let r := (a + b) % s.mod
  (r, resFlags s r (some (Nat.ble s.mod (a + b)))
        (some ((msb s a == msb s b) && (msb s r != msb s a))))

@[inline] def subF (s : Sz) (x y : Nat) : Nat × Flags :=
  let a := x % s.mod
  let b := y % s.mod
  let r := (a + s.mod - b) % s.mod
  (r, resFlags s r (some (Nat.blt a b))
        (some ((msb s a != msb s b) && (msb s r != msb s a))))

@[inline] def logicF (s : Sz) (x : Nat) : Nat × Flags :=
  let r := x % s.mod
  (r, resFlags s r (some false) (some false))

/-! ## Shifts (`c` is the already-masked count) -/

@[inline] def shlF (s : Sz) (x c : Nat) (old : Flags) : Nat × Flags :=
  let a := x % s.mod
  bif Nat.beq c 0 then (a, old)
  else
    let r := Nat.shiftLeft a c % s.mod
    let cf := msb s (Nat.shiftLeft a (c - 1) % s.mod)
    (r, resFlags s r (some cf) (bif Nat.beq c 1 then some (msb s r != cf) else none))

@[inline] def shrF (s : Sz) (x c : Nat) (old : Flags) : Nat × Flags :=
  let a := x % s.mod
  bif Nat.beq c 0 then (a, old)
  else
    let r := Nat.shiftRight a c
    let cf := Nat.beq (Nat.shiftRight a (c - 1) % 2) 1
    (r, resFlags s r (some cf) (bif Nat.beq c 1 then some (msb s a) else none))

@[inline] def sarF (s : Sz) (x c : Nat) (old : Flags) : Nat × Flags :=
  let a := x % s.mod
  bif Nat.beq c 0 then (a, old)
  else
    let r := bif msb s a then Nat.shiftRight a c + (s.mod - Nat.shiftLeft 1 (s.bits - c))
             else Nat.shiftRight a c
    let cf := Nat.beq (Nat.shiftRight a (c - 1) % 2) 1
    (r, resFlags s r (some cf) (bif Nat.beq c 1 then some false else none))

/-! ## Multiply and divide -/

/-- Two-operand `imul`: truncated signed product; CF=OF=1 iff it did not fit. -/
@[inline] def imulF (s : Sz) (x y : Nat) : Nat × Flags :=
  let neg := msb s x != msb s y
  let p := absS s x * absS s y
  let r := bif neg then negS s (p % s.mod) else p % s.mod
  let ovf := bif neg then Nat.blt s.half p else Nat.ble s.half p
  (r, { cf := some ovf, pf := none, zf := none, sf := none, of_ := some ovf })

/-- One-operand `mul`: (low, high, flags). -/
@[inline] def mulF (s : Sz) (x y : Nat) : Nat × Nat × Flags :=
  let p := (x % s.mod) * (y % s.mod)
  let hi := p / s.mod
  let big := !(Nat.beq hi 0)
  (p % s.mod, hi, { cf := some big, pf := none, zf := none, sf := none, of_ := some big })

/-- `div`: (quotient, remainder), or `none` for #DE. -/
def divU (s : Sz) (hi lo d : Nat) : Option (Nat × Nat) :=
  let dv := d % s.mod
  bif Nat.beq dv 0 then none
  else
    let n := (hi % s.mod) * s.mod + lo % s.mod
    let q := n / dv
    bif Nat.ble s.mod q then none else some (q, n % dv)

/-- `idiv`: (quotient, remainder) rounding toward zero, or `none` for #DE. -/
def divS (s : Sz) (hi lo d : Nat) : Option (Nat × Nat) :=
  let dm := s.mod * s.mod
  let n := (hi % s.mod) * s.mod + lo % s.mod
  let nneg := Nat.ble (dm / 2) n
  let na := bif nneg then dm - n else n
  let dneg := msb s d
  let da := absS s d
  bif Nat.beq da 0 then none
  else
    let q := na / da
    let r := na % da
    let qneg := nneg != dneg
    bif (bif qneg then Nat.blt s.half q else Nat.ble s.half q) then none
    else some (bif qneg then negS s q else q, bif nneg then negS s r else r)

/-! ## Bit counting, byte swap, CRC32C -/

def popcntAux (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x % 2 + popcntAux (x / 2) n

/-- Leading zeros among the low `n` bits (for `x < 2^n`). -/
def lzcntAux (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bif Nat.beq (Nat.shiftRight x n) 0 then lzcntAux x n + 1 else 0

def tzcntAux (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bif Nat.beq (x % 2) 0 then tzcntAux (x / 2) n + 1 else 0

/-- Reverse the `n` low bytes of `x`. -/
def revBytes (x : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => revBytes (x / 256) n (acc * 256 + x % 256)

/-- One bit step of the reflected CRC32C (Castagnoli) polynomial. -/
@[inline] def crcBit (c : Nat) : Nat :=
  bif Nat.beq (c % 2) 1 then Nat.xor (c / 2) 0x82F63B78 else c / 2

def crcBits : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => crcBits n (crcBit c)

/-- Fold `n` little-endian bytes of `x` into CRC state `c`. -/
def crcBytes : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | n + 1, x, c => crcBytes n (x / 256) (crcBits 8 (Nat.xor c (x % 256)))

end X64
