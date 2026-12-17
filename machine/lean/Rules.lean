/-
  machine/lean/Rules.lean
  Tactile Machine Dialect-Pair Proofs (L6 `machine/lean`):
  A64 Instruction-Selection & Algebraic Rewrite Rules over `Pcb.sym_eval`.:


  1. matching `#[ext_op]` ghost functions (`clzRec`/`k_clz`, `rbitRec`/`k_rbit`,
     `crc32BitsRec`/`crc32BytesRec`/`k_crc32`/`k_crc32c`) and `a64SymEnv: Pcb.SymEnv`.
  2. Verified `Pcb.Rule` definitions and `Pcb.rule_valid a64SymEnv` theorems for:
     - Arithmetic (`add_comm`, `mul_comm`, `sub_self`, `mul_zero`, `mul_pow2_is_shl`,
       `add_zero`, `sub_zero`, `mul_one`, fused `madd`/`msub`);
     - Bitwise (`and_comm`, `or_comm`, `xor_comm`, `xor_self`, `and_self`,
       A64 `bic`/`orn`/`eon` inverted-operand selection);
     - Shifts (`shl_zero`, `lshr_zero`, `udiv_pow2_is_lshr`, `urem_pow2_is_and`);
     - Checked `adds`/`subs` + `b.cond` (`b.cs`/`b.cc`/`b.vs`) overflow equivalence theorems
       matching `Pcb.evalChkBin` identically, plus `rule_adds_sel` / `rule_subs_sel`;
     - Load/store address folding (`addr_off`, `addr_scaled`, `addr_zero_fold`);
     - `k_clz`, `k_rbit`, `k_crc32`, `k_crc32c` `#[ext_op]` selection rules.
  3. Bundled `a64RuleLibrary` with `a64RuleLibrary_all_valid`.

  All definitions obey the kernel data rules, `numNested = 0`, zero `sorry`, zero `axiom`,
  zero `Classical`, zero `partial`/`unsafe`.
-/
import pcb.lean.Sim

open Pcb

namespace Machine

/-! ## 1. A64 Extension Operations (`k_clz`, `k_rbit`, `k_crc32`, `k_crc32c`) -/

/-- IEEE 802.3 reflected CRC-32 polynomial (`0xEDB8_8320`, `tcb/spec/machine/rtl.tl`). -/
@[inline] def CRC32_IEEE_POLY : Nat := 0xedb88320

/-- Castagnoli reflected CRC-32C polynomial (`0x82F6_3B78`, `tcb/spec/machine/rtl.tl`). -/
@[inline] def CRC32C_POLY : Nat := 0x82f63b78

/-- Recursive leading-zero counter from `bit - 1` down to `0` (`tcb/spec/machine/word.tl`). -/
def clzRec (v : Nat) : Nat → Nat
  | 0 => 0
  | bit + 1 =>
    if Nat.beq ((Nat.shiftRight v bit) % 2) 1 then 0
    else 1 + clzRec v bit

/-- Width-parameterized count-leading-zeros in masked `Nat`. -/
@[inline] def k_clz_nat (w : W) (x : Nat) : Nat :=
  clzRec (x % w.modulus) w.bits

/-- 64-bit `clz x_d, x_n` value semantics (`tcb/spec/isa/a64/conv.tl`). -/
@[inline] def k_clz (x : Nat) : Nat := k_clz_nat .W64 x

theorem clzRec_le (v : Nat) : ∀ bit : Nat, clzRec v bit ≤ bit
  | 0 => Nat.le_refl 0
  | bit + 1 => by
    unfold clzRec
    split
    · exact Nat.zero_le _
    · have ih := clzRec_le v bit
      omega

theorem clzRec_zero : ∀ bit : Nat, clzRec 0 bit = bit
  | 0 => rfl
  | bit + 1 => by
    unfold clzRec
    have hZ : Nat.shiftRight 0 bit = 0 := Nat.zero_shiftRight bit
    rw [hZ]
    simp only [Nat.zero_mod, Nat.beq_eq, Nat.zero_ne_one, ↓reduceIte]
    rw [clzRec_zero bit]
    omega

theorem k_clz_le_bits (w : W) (x : Nat) : k_clz_nat w x ≤ w.bits :=
  clzRec_le (x % w.modulus) w.bits

theorem k_clz_zero (w : W) : k_clz_nat w 0 = w.bits := by
  unfold k_clz_nat
  rw [Nat.zero_mod]
  exact clzRec_zero w.bits

/-- Recursive bit-reversal accumulator across `rem` low bits (`tcb/spec/machine/word.tl`). -/
def rbitRec (v : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | rem + 1, acc => rbitRec (v / 2) rem (acc * 2 + (v % 2))

/-- Width-parameterized bit-reverse in masked `Nat` (A64 `rbit`). -/
@[inline] def k_rbit_nat (w : W) (x : Nat) : Nat :=
  rbitRec (x % w.modulus) w.bits 0 % w.modulus

/-- 64-bit `rbit x_d, x_n` value semantics (`tcb/spec/isa/a64/conv.tl`). -/
@[inline] def k_rbit (x : Nat) : Nat := k_rbit_nat .W64 x

theorem k_rbit_lt_modulus (w : W) (x : Nat) : k_rbit_nat w x < w.modulus :=
  Nat.mod_lt _ (W.modulus_pos w)

/-- Recursive reflected CRC-32 bit stepper across `rem` bits (`tcb/spec/machine/word.tl`). -/
def crc32BitsRec (poly : Nat) : Nat → Nat → Nat
  | crc, 0 => crc
  | crc, rem + 1 =>
    let nextCrc :=
      if Nat.beq (crc % 2) 1 then Nat.xor (crc / 2) poly
      else crc / 2
    crc32BitsRec poly nextCrc rem

/-- Recursive reflected CRC-32 byte folder across `rem` little-endian bytes. -/
def crc32BytesRec (poly : Nat) : Nat → Nat → Nat → Nat
  | crc, _, 0 => crc
  | crc, data, rem + 1 =>
    let crc' := crc32BitsRec poly (Nat.xor crc (data % 256)) 8
    crc32BytesRec poly crc' (data / 256) rem

@[inline] def wByteCount : W → Nat
  | .W8  => 1
  | .W16 => 2
  | .W32 => 4
  | .W64 => 8

/-- IEEE 802.3 `crc32{b,h,w,x}` value semantics folding `w` low bytes of `data` into 32-bit `crc`. -/
@[inline] def k_crc32_nat (w : W) (crc data : Nat) : Nat :=
  crc32BytesRec CRC32_IEEE_POLY (crc % W.W32.modulus) (data % w.modulus) (wByteCount w) % W.W32.modulus

/-- Castagnoli `crc32c{b,h,w,x}` value semantics folding `w` low bytes of `data` into 32-bit `crc`. -/
@[inline] def k_crc32c_nat (w : W) (crc data : Nat) : Nat :=
  crc32BytesRec CRC32C_POLY (crc % W.W32.modulus) (data % w.modulus) (wByteCount w) % W.W32.modulus

theorem k_crc32_lt_u32 (w : W) (crc data : Nat) : k_crc32_nat w crc data < W.W32.modulus :=
  Nat.mod_lt _ (W.modulus_pos .W32)

theorem k_crc32c_lt_u32 (w : W) (crc data : Nat) : k_crc32c_nat w crc data < W.W32.modulus :=
  Nat.mod_lt _ (W.modulus_pos .W32)

/-! ## 2. Stable `OpKey` Constants & `a64SymEnv : Pcb.SymEnv` (GMP `Nat.beq`) -/

-- Core `std::num` extension keys
@[inline] def keyCoreClz64    : OpKey := { raw := 0x0001 }
@[inline] def keyCoreClz32    : OpKey := { raw := 0x0002 }
@[inline] def keyCoreRbit64   : OpKey := { raw := 0x0003 }
@[inline] def keyCoreRbit32   : OpKey := { raw := 0x0004 }
@[inline] def keyCoreCrc32B   : OpKey := { raw := 0x0010 }
@[inline] def keyCoreCrc32H   : OpKey := { raw := 0x0011 }
@[inline] def keyCoreCrc32W   : OpKey := { raw := 0x0012 }
@[inline] def keyCoreCrc32X   : OpKey := { raw := 0x0013 }
@[inline] def keyCoreCrc32cB  : OpKey := { raw := 0x0014 }
@[inline] def keyCoreCrc32cH  : OpKey := { raw := 0x0015 }
@[inline] def keyCoreCrc32cW  : OpKey := { raw := 0x0016 }
@[inline] def keyCoreCrc32cX  : OpKey := { raw := 0x0017 }

-- A64 selected instruction keys
@[inline] def keyA64Clz64     : OpKey := { raw := 0xA6400001 }
@[inline] def keyA64Clz32     : OpKey := { raw := 0xA6400002 }
@[inline] def keyA64Rbit64    : OpKey := { raw := 0xA6400003 }
@[inline] def keyA64Rbit32    : OpKey := { raw := 0xA6400004 }
@[inline] def keyA64Crc32B    : OpKey := { raw := 0xA6400010 }
@[inline] def keyA64Crc32H    : OpKey := { raw := 0xA6400011 }
@[inline] def keyA64Crc32W    : OpKey := { raw := 0xA6400012 }
@[inline] def keyA64Crc32X    : OpKey := { raw := 0xA6400013 }
@[inline] def keyA64Crc32cB   : OpKey := { raw := 0xA6400014 }
@[inline] def keyA64Crc32cH   : OpKey := { raw := 0xA6400015 }
@[inline] def keyA64Crc32cW   : OpKey := { raw := 0xA6400016 }
@[inline] def keyA64Crc32cX   : OpKey := { raw := 0xA6400017 }

-- A64 fused / inverted / flag-setting / addressing instruction keys
@[inline] def keyA64Madd64    : OpKey := { raw := 0xA6400020 }
@[inline] def keyA64Msub64    : OpKey := { raw := 0xA6400021 }
@[inline] def keyA64Madd32    : OpKey := { raw := 0xA6400022 }
@[inline] def keyA64Msub32    : OpKey := { raw := 0xA6400023 }
@[inline] def keyA64Bic64     : OpKey := { raw := 0xA6400030 }
@[inline] def keyA64Orn64     : OpKey := { raw := 0xA6400031 }
@[inline] def keyA64Eon64     : OpKey := { raw := 0xA6400032 }
@[inline] def keyA64Bic32     : OpKey := { raw := 0xA6400033 }
@[inline] def keyA64Orn32     : OpKey := { raw := 0xA6400034 }
@[inline] def keyA64Eon32     : OpKey := { raw := 0xA6400035 }
@[inline] def keyA64Adds64    : OpKey := { raw := 0xA6400040 }
@[inline] def keyA64Subs64    : OpKey := { raw := 0xA6400041 }
@[inline] def keyA64Adds32    : OpKey := { raw := 0xA6400042 }
@[inline] def keyA64Subs32    : OpKey := { raw := 0xA6400043 }
@[inline] def keyA64AddrOff   : OpKey := { raw := 0xA6400050 }
@[inline] def keyA64AddrScale : OpKey := { raw := 0xA6400051 }

@[inline] def keyCoreCrc32 : W → OpKey
  | .W8 => keyCoreCrc32B | .W16 => keyCoreCrc32H | .W32 => keyCoreCrc32W | .W64 => keyCoreCrc32X

@[inline] def keyA64Crc32 : W → OpKey
  | .W8 => keyA64Crc32B | .W16 => keyA64Crc32H | .W32 => keyA64Crc32W | .W64 => keyA64Crc32X

@[inline] def keyCoreCrc32c : W → OpKey
  | .W8 => keyCoreCrc32cB | .W16 => keyCoreCrc32cH | .W32 => keyCoreCrc32cW | .W64 => keyCoreCrc32cX

@[inline] def keyA64Crc32c : W → OpKey
  | .W8 => keyA64Crc32cB | .W16 => keyA64Crc32cH | .W32 => keyA64Crc32cW | .W64 => keyA64Crc32cX

/-- Evaluate an A64 or Core extension `OpKey` in masked `Nat` using GMP-accelerated `Nat.beq`. -/
def a64ExtEval (k : OpKey) (args : List Nat) : Option Nat :=
  let r := k.raw.toNat
  if Nat.beq r 0x0001 || Nat.beq r 0xA6400001 then
    match args with | [x] => some (k_clz_nat .W64 x) | _ => none
  else if Nat.beq r 0x0002 || Nat.beq r 0xA6400002 then
    match args with | [x] => some (k_clz_nat .W32 x) | _ => none
  else if Nat.beq r 0x0003 || Nat.beq r 0xA6400003 then
    match args with | [x] => some (k_rbit_nat .W64 x) | _ => none
  else if Nat.beq r 0x0004 || Nat.beq r 0xA6400004 then
    match args with | [x] => some (k_rbit_nat .W32 x) | _ => none
  else if Nat.beq r 0x0010 || Nat.beq r 0xA6400010 then
    match args with | [c, d] => some (k_crc32_nat .W8 c d) | _ => none
  else if Nat.beq r 0x0011 || Nat.beq r 0xA6400011 then
    match args with | [c, d] => some (k_crc32_nat .W16 c d) | _ => none
  else if Nat.beq r 0x0012 || Nat.beq r 0xA6400012 then
    match args with | [c, d] => some (k_crc32_nat .W32 c d) | _ => none
  else if Nat.beq r 0x0013 || Nat.beq r 0xA6400013 then
    match args with | [c, d] => some (k_crc32_nat .W64 c d) | _ => none
  else if Nat.beq r 0x0014 || Nat.beq r 0xA6400014 then
    match args with | [c, d] => some (k_crc32c_nat .W8 c d) | _ => none
  else if Nat.beq r 0x0015 || Nat.beq r 0xA6400015 then
    match args with | [c, d] => some (k_crc32c_nat .W16 c d) | _ => none
  else if Nat.beq r 0x0016 || Nat.beq r 0xA6400016 then
    match args with | [c, d] => some (k_crc32c_nat .W32 c d) | _ => none
  else if Nat.beq r 0x0017 || Nat.beq r 0xA6400017 then
    match args with | [c, d] => some (k_crc32c_nat .W64 c d) | _ => none
  else if Nat.beq r 0xA6400020 then
    match args with
    | [ra, rn, rm] => some (((ra % W.W64.modulus) + ((rn % W.W64.modulus) * (rm % W.W64.modulus)) % W.W64.modulus) % W.W64.modulus)
    | _ => none
  else if Nat.beq r 0xA6400021 then
    match args with
    | [ra, rn, rm] => some (((ra % W.W64.modulus) + W.W64.modulus - ((rn % W.W64.modulus) * (rm % W.W64.modulus)) % W.W64.modulus) % W.W64.modulus)
    | _ => none
  else if Nat.beq r 0xA6400022 then
    match args with
    | [ra, rn, rm] => some (((ra % W.W32.modulus) + ((rn % W.W32.modulus) * (rm % W.W32.modulus)) % W.W32.modulus) % W.W32.modulus)
    | _ => none
  else if Nat.beq r 0xA6400023 then
    match args with
    | [ra, rn, rm] => some (((ra % W.W32.modulus) + W.W32.modulus - ((rn % W.W32.modulus) * (rm % W.W32.modulus)) % W.W32.modulus) % W.W32.modulus)
    | _ => none
  else if Nat.beq r 0xA6400030 then
    match args with | [x, y] => some (Nat.land (x % W.W64.modulus) (W.W64.maxVal - (y % W.W64.modulus))) | _ => none
  else if Nat.beq r 0xA6400031 then
    match args with | [x, y] => some (Nat.lor (x % W.W64.modulus) (W.W64.maxVal - (y % W.W64.modulus))) | _ => none
  else if Nat.beq r 0xA6400032 then
    match args with | [x, y] => some (Nat.xor (x % W.W64.modulus) (W.W64.maxVal - (y % W.W64.modulus))) | _ => none
  else if Nat.beq r 0xA6400033 then
    match args with | [x, y] => some (Nat.land (x % W.W32.modulus) (W.W32.maxVal - (y % W.W32.modulus))) | _ => none
  else if Nat.beq r 0xA6400034 then
    match args with | [x, y] => some (Nat.lor (x % W.W32.modulus) (W.W32.maxVal - (y % W.W32.modulus))) | _ => none
  else if Nat.beq r 0xA6400035 then
    match args with | [x, y] => some (Nat.xor (x % W.W32.modulus) (W.W32.maxVal - (y % W.W32.modulus))) | _ => none
  else if Nat.beq r 0xA6400040 then
    match args with | [x, y] => some (((x % W.W64.modulus) + (y % W.W64.modulus)) % W.W64.modulus) | _ => none
  else if Nat.beq r 0xA6400041 then
    match args with | [x, y] => some (((x % W.W64.modulus) + W.W64.modulus - (y % W.W64.modulus)) % W.W64.modulus) | _ => none
  else if Nat.beq r 0xA6400042 then
    match args with | [x, y] => some (((x % W.W32.modulus) + (y % W.W32.modulus)) % W.W32.modulus) | _ => none
  else if Nat.beq r 0xA6400043 then
    match args with | [x, y] => some (((x % W.W32.modulus) + W.W32.modulus - (y % W.W32.modulus)) % W.W32.modulus) | _ => none
  else if Nat.beq r 0xA6400050 then
    match args with | [b, off] => some (((b % W.W64.modulus) + (off % W.W64.modulus)) % W.W64.modulus) | _ => none
  else if Nat.beq r 0xA6400051 then
    match args with
    | [b, idx, sh] =>
      let shifted := (Nat.shiftLeft (idx % W.W64.modulus) (sh % 64)) % W.W64.modulus
      some (((b % W.W64.modulus) + shifted) % W.W64.modulus)
    | _ => none
  else none

/-- Scalar sort signatures for A64 extension keys in `SymEnv`. -/
def a64ExtSorts (k : OpKey) : Option (List ScalarSort × ScalarSort) :=
  let r := k.raw.toNat
  if Nat.beq r 0x0001 || Nat.beq r 0xA6400001 ||
     Nat.beq r 0x0003 || Nat.beq r 0xA6400003 then
    some ([.word .W64], .word .W64)
  else if Nat.beq r 0x0002 || Nat.beq r 0xA6400002 ||
          Nat.beq r 0x0004 || Nat.beq r 0xA6400004 then
    some ([.word .W32], .word .W32)
  else if Nat.beq r 0x0010 || Nat.beq r 0xA6400010 ||
          Nat.beq r 0x0014 || Nat.beq r 0xA6400014 then
    some ([.word .W32, .word .W8], .word .W32)
  else if Nat.beq r 0x0011 || Nat.beq r 0xA6400011 ||
          Nat.beq r 0x0015 || Nat.beq r 0xA6400015 then
    some ([.word .W32, .word .W16], .word .W32)
  else if Nat.beq r 0x0012 || Nat.beq r 0xA6400012 ||
          Nat.beq r 0x0016 || Nat.beq r 0xA6400016 then
    some ([.word .W32, .word .W32], .word .W32)
  else if Nat.beq r 0x0013 || Nat.beq r 0xA6400013 ||
          Nat.beq r 0x0017 || Nat.beq r 0xA6400017 then
    some ([.word .W32, .word .W64], .word .W32)
  else if Nat.beq r 0xA6400020 || Nat.beq r 0xA6400021 then
    some ([.word .W64, .word .W64, .word .W64], .word .W64)
  else if Nat.beq r 0xA6400022 || Nat.beq r 0xA6400023 then
    some ([.word .W32, .word .W32, .word .W32], .word .W32)
  else if Nat.beq r 0xA6400030 || Nat.beq r 0xA6400031 ||
          Nat.beq r 0xA6400032 || Nat.beq r 0xA6400040 ||
          Nat.beq r 0xA6400041 || Nat.beq r 0xA6400050 then
    some ([.word .W64, .word .W64], .word .W64)
  else if Nat.beq r 0xA6400033 || Nat.beq r 0xA6400034 ||
          Nat.beq r 0xA6400035 || Nat.beq r 0xA6400042 ||
          Nat.beq r 0xA6400043 then
    some ([.word .W32, .word .W32], .word .W32)
  else if Nat.beq r 0xA6400051 then
    some ([.word .W64, .word .W64, .anyWord], .word .W64)
  else none

/-- Canonical A64 symbolic environment for `Pcb.sym_eval` and `Pcb.rule_valid`. -/
def a64SymEnv : SymEnv where
  ext      := a64ExtEval
  extSorts := a64ExtSorts

/-! ## 3. Helper Pattern Builders & Masked-Nat Arithmetic Lemmas -/

@[inline] def patBin (b : Bin) (w : W) (p1 p2 : SymPat) : SymPat :=
  .Op (.Word b w) (.cons p1 (.cons p2 .nil))

@[inline] def patNot (w : W) (p : SymPat) : SymPat :=
  .Op (.BitNot w) (.cons p .nil)

@[inline] def patExt1 (k : OpKey) (p1 : SymPat) : SymPat :=
  .Op (.Ext k) (.cons p1 .nil)

@[inline] def patExt2 (k : OpKey) (p1 p2 : SymPat) : SymPat :=
  .Op (.Ext k) (.cons p1 (.cons p2 .nil))

@[inline] def patExt3 (k : OpKey) (p1 p2 p3 : SymPat) : SymPat :=
  .Op (.Ext k) (.cons p1 (.cons p2 (.cons p3 .nil)))

theorem natBle_eq_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hc : Nat.ble a b with
  | false => rfl
  | true => have := Nat.ble_eq.mp hc; omega

private theorem two_pow_lt_two_pow : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | a, b + 1, h => by
    have hPos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt =>
      have ih := two_pow_lt_two_pow hlt
      rw [Nat.pow_succ]
      omega
    | inr heq =>
      subst heq
      rw [Nat.pow_succ]
      omega

theorem two_pow_lt_modulus {w : W} {k : Nat} (hk : k < w.bits) :
    2 ^ k < w.modulus := by
  rw [W.modulus_eq_pow]
  exact two_pow_lt_two_pow hk

theorem two_pow_mod_modulus {w : W} {k : Nat} (hk : k < w.bits) :
    (2 ^ k) % w.modulus = 2 ^ k :=
  Nat.mod_eq_of_lt (two_pow_lt_modulus hk)

theorem land_two_pow_sub_one (a k : Nat) :
    Nat.land a (2 ^ k - 1) = a % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (a &&& (2 ^ k - 1)).testBit i = (a % 2 ^ k).testBit i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  have hMask : (2 ^ k - 1).testBit i = decide (i < k) := by
    have hEq : 2 ^ k - 1 = bitsMask k := by
      unfold bitsMask
      change 2 ^ k - 1 = 1 <<< k - 1
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hEq]
    exact testBit_bitsMask k i
  rw [hMask, Bool.and_comm]

theorem mod_pow2_of_mod_modulus {w : W} {k : Nat} (hk : k < w.bits) (a : Nat) :
    (a % w.modulus) % 2 ^ k = a % 2 ^ k := by
  have hDiv : 2 ^ k ∣ w.modulus := by
    rw [W.modulus_eq_pow]
    exact Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)
  exact Nat.mod_mod_of_dvd a hDiv

/-! ## 4. Verified Arithmetic Selection & Algebraic Rules -/

def rule_add_comm (w : W) : Rule :=
  { lhs := patBin .Add w (.Var 0) (.Var 1), rhs := patBin .Add w (.Var 1) (.Var 0) }

theorem rule_add_comm_valid (w : W) : rule_valid a64SymEnv (rule_add_comm w) :=
  rule_check_sound a64SymEnv (rule_add_comm w) (by cases w <;> decide)

def rule_mul_comm (w : W) : Rule :=
  { lhs := patBin .Mul w (.Var 0) (.Var 1), rhs := patBin .Mul w (.Var 1) (.Var 0) }

theorem rule_mul_comm_valid (w : W) : rule_valid a64SymEnv (rule_mul_comm w) :=
  rule_check_sound a64SymEnv (rule_mul_comm w) (by cases w <;> decide)

def rule_sub_self (w : W) : Rule :=
  { lhs := patBin .Sub w (.Var 0) (.Var 0), rhs := patBin .Mul w (.Var 0) (.Lit 0) }

theorem rule_sub_self_valid (w : W) : rule_valid a64SymEnv (rule_sub_self w) := by
  intro env _
  simp only [rule_sub_self, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with
  | none => rfl
  | some x =>
    simp only [symEvalOp, evalWrapBin]
    have hSub : (x % w.modulus + w.modulus - x % w.modulus) % w.modulus = 0 := by
      have hEq : x % w.modulus + w.modulus - x % w.modulus = w.modulus := by omega
      rw [hEq, Nat.mod_self]
    rw [hSub]; simp

def rule_mul_zero (w : W) : Rule :=
  { lhs := patBin .Mul w (.Var 0) (.Lit 0), rhs := patBin .And w (.Var 0) (.Lit 0) }

theorem rule_mul_zero_valid (w : W) : rule_valid a64SymEnv (rule_mul_zero w) := by
  intro env _
  simp only [rule_mul_zero, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with
  | none => rfl
  | some x => simp [symEvalOp, evalWrapBin]

def rule_add_zero (w : W) : Rule :=
  { lhs := patBin .Add w (patBin .Add w (.Var 0) (.Var 1)) (.Lit 0),
    rhs := patBin .Add w (.Var 0) (.Var 1) }

theorem rule_add_zero_valid (w : W) : rule_valid a64SymEnv (rule_add_zero w) :=
  rule_check_sound a64SymEnv (rule_add_zero w) (by cases w <;> decide)

def rule_sub_zero (w : W) : Rule :=
  { lhs := patBin .Sub w (patBin .Add w (.Var 0) (.Var 1)) (.Lit 0),
    rhs := patBin .Add w (.Var 0) (.Var 1) }

theorem rule_sub_zero_valid (w : W) : rule_valid a64SymEnv (rule_sub_zero w) :=
  rule_check_sound a64SymEnv (rule_sub_zero w) (by cases w <;> decide)

def rule_mul_one (w : W) : Rule :=
  { lhs := patBin .Mul w (patBin .Add w (.Var 0) (.Var 1)) (.Lit 1),
    rhs := patBin .Add w (.Var 0) (.Var 1) }

theorem rule_mul_one_valid (w : W) : rule_valid a64SymEnv (rule_mul_one w) :=
  rule_check_sound a64SymEnv (rule_mul_one w) (by cases w <;> decide)

/-- **`std::num::mul_pow2_is_shl`**:
    For every width `w` and shift amount `k < w.bits`, `mul(x, 2^k) == shl(x, k)`. -/
def rule_mul_pow2_is_shl (w : W) (k : Nat) : Rule :=
  { lhs := patBin .Mul w (.Var 0) (.Lit (2 ^ k)),
    rhs := patBin .Shl w (.Var 0) (.Lit k) }

theorem rule_mul_pow2_is_shl_valid (w : W) (k : Nat) (hk : k < w.bits) :
    rule_valid a64SymEnv (rule_mul_pow2_is_shl w k) := by
  intro env _
  simp only [rule_mul_pow2_is_shl, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with
  | none => rfl
  | some x =>
    simp only [symEvalOp, evalWrapBin]
    rw [two_pow_mod_modulus hk, Nat.mod_eq_of_lt hk]
    change some ((x % w.modulus * 2 ^ k) % w.modulus) =
      some (((x % w.modulus) <<< k) % w.modulus)
    rw [Nat.shiftLeft_eq]

/-- Fused A64 `madd xd, xn, xm, xa` (`ra + rn * rm`). -/
def rule_madd64_sel : Rule :=
  { lhs := patBin .Add .W64 (.Var 0) (patBin .Mul .W64 (.Var 1) (.Var 2)),
    rhs := patExt3 keyA64Madd64 (.Var 0) (.Var 1) (.Var 2) }

theorem rule_madd64_sel_valid : rule_valid a64SymEnv rule_madd64_sel := by
  intro env _
  simp only [rule_madd64_sel, patBin, patExt3, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some a =>
  cases env.get 1 with | none => rfl | some b =>
  cases env.get 2 with | none => rfl | some c =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Madd64]
  change some (((a % W.W64.modulus) + (((b % W.W64.modulus) * (c % W.W64.modulus)) % W.W64.modulus) % W.W64.modulus) % W.W64.modulus) =
    some (((a % W.W64.modulus) + ((b % W.W64.modulus) * (c % W.W64.modulus)) % W.W64.modulus) % W.W64.modulus)
  rw [Nat.mod_mod]

/-- Fused A64 `msub xd, xn, xm, xa` (`ra - rn * rm`). -/
def rule_msub64_sel : Rule :=
  { lhs := patBin .Sub .W64 (.Var 0) (patBin .Mul .W64 (.Var 1) (.Var 2)),
    rhs := patExt3 keyA64Msub64 (.Var 0) (.Var 1) (.Var 2) }

theorem rule_msub64_sel_valid : rule_valid a64SymEnv rule_msub64_sel := by
  intro env _
  simp only [rule_msub64_sel, patBin, patExt3, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some a =>
  cases env.get 1 with | none => rfl | some b =>
  cases env.get 2 with | none => rfl | some c =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Msub64]
  change some (((a % W.W64.modulus) + W.W64.modulus - (((b % W.W64.modulus) * (c % W.W64.modulus)) % W.W64.modulus) % W.W64.modulus) % W.W64.modulus) =
    some (((a % W.W64.modulus) + W.W64.modulus - ((b % W.W64.modulus) * (c % W.W64.modulus)) % W.W64.modulus) % W.W64.modulus)
  rw [Nat.mod_mod]

/-- 32-bit fused `madd wd, wn, wm, wa`. -/
def rule_madd32_sel : Rule :=
  { lhs := patBin .Add .W32 (.Var 0) (patBin .Mul .W32 (.Var 1) (.Var 2)),
    rhs := patExt3 keyA64Madd32 (.Var 0) (.Var 1) (.Var 2) }

theorem rule_madd32_sel_valid : rule_valid a64SymEnv rule_madd32_sel := by
  intro env _
  simp only [rule_madd32_sel, patBin, patExt3, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some a =>
  cases env.get 1 with | none => rfl | some b =>
  cases env.get 2 with | none => rfl | some c =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Madd32]
  change some (((a % W.W32.modulus) + (((b % W.W32.modulus) * (c % W.W32.modulus)) % W.W32.modulus) % W.W32.modulus) % W.W32.modulus) =
    some (((a % W.W32.modulus) + ((b % W.W32.modulus) * (c % W.W32.modulus)) % W.W32.modulus) % W.W32.modulus)
  rw [Nat.mod_mod]

/-- 32-bit fused `msub wd, wn, wm, wa`. -/
def rule_msub32_sel : Rule :=
  { lhs := patBin .Sub .W32 (.Var 0) (patBin .Mul .W32 (.Var 1) (.Var 2)),
    rhs := patExt3 keyA64Msub32 (.Var 0) (.Var 1) (.Var 2) }

theorem rule_msub32_sel_valid : rule_valid a64SymEnv rule_msub32_sel := by
  intro env _
  simp only [rule_msub32_sel, patBin, patExt3, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some a =>
  cases env.get 1 with | none => rfl | some b =>
  cases env.get 2 with | none => rfl | some c =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Msub32]
  change some (((a % W.W32.modulus) + W.W32.modulus - (((b % W.W32.modulus) * (c % W.W32.modulus)) % W.W32.modulus) % W.W32.modulus) % W.W32.modulus) =
    some (((a % W.W32.modulus) + W.W32.modulus - ((b % W.W32.modulus) * (c % W.W32.modulus)) % W.W32.modulus) % W.W32.modulus)
  rw [Nat.mod_mod]

/-! ## 5. Verified Bitwise Selection Rules (`and`/`orr`/`eor`/`bic`/`orn`/`eon`) -/

def rule_and_comm (w : W) : Rule :=
  { lhs := patBin .And w (.Var 0) (.Var 1), rhs := patBin .And w (.Var 1) (.Var 0) }
theorem rule_and_comm_valid (w : W) : rule_valid a64SymEnv (rule_and_comm w) :=
  rule_check_sound a64SymEnv (rule_and_comm w) (by cases w <;> decide)

def rule_or_comm (w : W) : Rule :=
  { lhs := patBin .Or w (.Var 0) (.Var 1), rhs := patBin .Or w (.Var 1) (.Var 0) }
theorem rule_or_comm_valid (w : W) : rule_valid a64SymEnv (rule_or_comm w) :=
  rule_check_sound a64SymEnv (rule_or_comm w) (by cases w <;> decide)

def rule_xor_comm (w : W) : Rule :=
  { lhs := patBin .Xor w (.Var 0) (.Var 1), rhs := patBin .Xor w (.Var 1) (.Var 0) }
theorem rule_xor_comm_valid (w : W) : rule_valid a64SymEnv (rule_xor_comm w) :=
  rule_check_sound a64SymEnv (rule_xor_comm w) (by cases w <;> decide)

def rule_xor_self (w : W) : Rule :=
  { lhs := patBin .Xor w (.Var 0) (.Var 0), rhs := patBin .And w (.Var 0) (.Lit 0) }

theorem rule_xor_self_valid (w : W) : rule_valid a64SymEnv (rule_xor_self w) := by
  intro env _
  simp only [rule_xor_self, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with
  | none => rfl
  | some x => simp [symEvalOp, evalWrapBin]

def rule_and_self (w : W) : Rule :=
  { lhs := patBin .And w (patBin .And w (.Var 0) (.Var 1)) (patBin .And w (.Var 0) (.Var 1)),
    rhs := patBin .And w (.Var 0) (.Var 1) }

theorem rule_and_self_valid (w : W) : rule_valid a64SymEnv (rule_and_self w) := by
  intro env _
  simp only [rule_and_self, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some x =>
  cases env.get 1 with | none => rfl | some y =>
  simp only [symEvalOp, evalWrapBin]
  have hMod : (Nat.land (x % w.modulus) (y % w.modulus)) % w.modulus =
      Nat.land (x % w.modulus) (y % w.modulus) := by
    have hLt : Nat.land (x % w.modulus) (y % w.modulus) < w.modulus := by
      have hLe : (x % w.modulus &&& y % w.modulus) ≤ x % w.modulus := Nat.and_le_left
      exact Nat.lt_of_le_of_lt hLe (Nat.mod_lt x (W.modulus_pos w))
    exact Nat.mod_eq_of_lt hLt
  rw [hMod]
  change some ((x % w.modulus &&& y % w.modulus) &&& (x % w.modulus &&& y % w.modulus)) =
    some (x % w.modulus &&& y % w.modulus)
  rw [Nat.and_self]

private theorem bitnot_lt_modulus (w : W) (y : Nat) :
    w.maxVal - (y % w.modulus) < w.modulus := by
  have hMax : w.maxVal + 1 = w.modulus := by cases w <;> decide
  omega

/-- A64 `bic xd, xn, xm` (`x & ~y`). -/
def rule_bic64_sel : Rule :=
  { lhs := patBin .And .W64 (.Var 0) (patNot .W64 (.Var 1)),
    rhs := patExt2 keyA64Bic64 (.Var 0) (.Var 1) }

theorem rule_bic64_sel_valid : rule_valid a64SymEnv rule_bic64_sel := by
  intro env _
  simp only [rule_bic64_sel, patBin, patNot, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some x =>
  cases env.get 1 with | none => rfl | some y =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Bic64]
  change some (Nat.land (x % W.W64.modulus) ((W.W64.maxVal - y % W.W64.modulus) % W.W64.modulus)) =
    some (Nat.land (x % W.W64.modulus) (W.W64.maxVal - y % W.W64.modulus))
  rw [Nat.mod_eq_of_lt (bitnot_lt_modulus .W64 y)]

/-- A64 `orn xd, xn, xm` (`x | ~y`). -/
def rule_orn64_sel : Rule :=
  { lhs := patBin .Or .W64 (.Var 0) (patNot .W64 (.Var 1)),
    rhs := patExt2 keyA64Orn64 (.Var 0) (.Var 1) }

theorem rule_orn64_sel_valid : rule_valid a64SymEnv rule_orn64_sel := by
  intro env _
  simp only [rule_orn64_sel, patBin, patNot, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some x =>
  cases env.get 1 with | none => rfl | some y =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Orn64]
  change some (Nat.lor (x % W.W64.modulus) ((W.W64.maxVal - y % W.W64.modulus) % W.W64.modulus)) =
    some (Nat.lor (x % W.W64.modulus) (W.W64.maxVal - y % W.W64.modulus))
  rw [Nat.mod_eq_of_lt (bitnot_lt_modulus .W64 y)]

/-- A64 `eon xd, xn, xm` (`x ^ ~y`). -/
def rule_eon64_sel : Rule :=
  { lhs := patBin .Xor .W64 (.Var 0) (patNot .W64 (.Var 1)),
    rhs := patExt2 keyA64Eon64 (.Var 0) (.Var 1) }

theorem rule_eon64_sel_valid : rule_valid a64SymEnv rule_eon64_sel := by
  intro env _
  simp only [rule_eon64_sel, patBin, patNot, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some x =>
  cases env.get 1 with | none => rfl | some y =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Eon64]
  change some (Nat.xor (x % W.W64.modulus) ((W.W64.maxVal - y % W.W64.modulus) % W.W64.modulus)) =
    some (Nat.xor (x % W.W64.modulus) (W.W64.maxVal - y % W.W64.modulus))
  rw [Nat.mod_eq_of_lt (bitnot_lt_modulus .W64 y)]

/-- 32-bit `bic wd, wn, wm`. -/
def rule_bic32_sel : Rule :=
  { lhs := patBin .And .W32 (.Var 0) (patNot .W32 (.Var 1)),
    rhs := patExt2 keyA64Bic32 (.Var 0) (.Var 1) }

theorem rule_bic32_sel_valid : rule_valid a64SymEnv rule_bic32_sel := by
  intro env _
  simp only [rule_bic32_sel, patBin, patNot, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some x =>
  cases env.get 1 with | none => rfl | some y =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64Bic32]
  change some (Nat.land (x % W.W32.modulus) ((W.W32.maxVal - y % W.W32.modulus) % W.W32.modulus)) =
    some (Nat.land (x % W.W32.modulus) (W.W32.maxVal - y % W.W32.modulus))
  rw [Nat.mod_eq_of_lt (bitnot_lt_modulus .W32 y)]

/-! ## 6. Verified Shift & Power-of-Two Division/Remainder Rules -/

def rule_shl_zero (w : W) : Rule :=
  { lhs := patBin .Shl w (patBin .Add w (.Var 0) (.Var 1)) (.Lit 0),
    rhs := patBin .Add w (.Var 0) (.Var 1) }

theorem rule_shl_zero_valid (w : W) : rule_valid a64SymEnv (rule_shl_zero w) :=
  rule_check_sound a64SymEnv (rule_shl_zero w) (by cases w <;> decide)

def rule_lshr_zero (w : W) : Rule :=
  { lhs := patBin .Shr w (patBin .Add w (.Var 0) (.Var 1)) (.Lit 0),
    rhs := patBin .Add w (.Var 0) (.Var 1) }

theorem rule_lshr_zero_valid (w : W) : rule_valid a64SymEnv (rule_lshr_zero w) := by
  intro env _
  simp only [rule_lshr_zero, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some x =>
  cases env.get 1 with | none => rfl | some y =>
  simp only [symEvalOp, evalWrapBin, PrimKey.isSigned, evalShr]
  have hMod : ((x % w.modulus + y % w.modulus) % w.modulus) % w.modulus =
      (x % w.modulus + y % w.modulus) % w.modulus := Nat.mod_mod _ _
  rw [hMod]
  have hZ : 0 % w.bits = 0 := Nat.zero_mod _
  rw [hZ]
  change some (((x % w.modulus + y % w.modulus) % w.modulus) >>> 0) = _
  rw [Nat.shiftRight_zero]

/-- Unsigned division by `2^k` (`k < w.bits`) selects to logical shift right `lsr #k`. -/
def rule_udiv_pow2_is_lshr (w : W) (k : Nat) : Rule :=
  { lhs := patBin .Div w (.Var 0) (.Lit (2 ^ k)),
    rhs := patBin .Shr w (.Var 0) (.Lit k) }

theorem rule_udiv_pow2_is_lshr_valid (w : W) (k : Nat) (hk : k < w.bits) :
    rule_valid a64SymEnv (rule_udiv_pow2_is_lshr w k) := by
  intro env _
  simp only [rule_udiv_pow2_is_lshr, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with
  | none => rfl
  | some x =>
    simp only [symEvalOp, evalWrapBin, PrimKey.isSigned, evalShr]
    rw [two_pow_mod_modulus hk, Nat.mod_eq_of_lt hk]
    have hNe : Nat.beq (2 ^ k) 0 = false := by
      have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
      cases h : Nat.beq (2 ^ k) 0 with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true h; omega
    rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    change some ((x % w.modulus) / 2 ^ k) = some ((x % w.modulus) >>> k)
    rw [Nat.shiftRight_eq_div_pow]

/-- Unsigned remainder by `2^k` (`k < w.bits`) selects to `and #(2^k - 1)`. -/
def rule_urem_pow2_is_and (w : W) (k : Nat) : Rule :=
  { lhs := patBin .Rem w (.Var 0) (.Lit (2 ^ k)),
    rhs := patBin .And w (.Var 0) (.Lit (2 ^ k - 1)) }

theorem rule_urem_pow2_is_and_valid (w : W) (k : Nat) (hk : k < w.bits) :
    rule_valid a64SymEnv (rule_urem_pow2_is_and w k) := by
  intro env _
  simp only [rule_urem_pow2_is_and, patBin, sym_eval, sym_eval_list]
  cases env.get 0 with
  | none => rfl
  | some x =>
    simp only [symEvalOp, evalWrapBin, PrimKey.isSigned]
    have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hLt : 2 ^ k < w.modulus := two_pow_lt_modulus hk
    have hSubLt : 2 ^ k - 1 < w.modulus := by omega
    rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt hSubLt]
    have hNe : Nat.beq (2 ^ k) 0 = false := by
      cases h : Nat.beq (2 ^ k) 0 with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true h; omega
    rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [land_two_pow_sub_one]

/-! ## 7. Checked `adds` / `subs` + `b.cond` Overflow Selection Rules -/

/-- A64 `adds` Carry flag `C = 1` iff unsigned sum `a%m + b%m ≥ m` (`b.cs` / `b.hs` traps). -/
@[inline] def addsCarryFlag (w : W) (x y : Nat) : Bool :=
  Nat.ble w.modulus ((x % w.modulus) + (y % w.modulus))

/-- A64 `adds` Overflow flag `V = 1` iff signed overflow occurred (`b.vs` traps). -/
@[inline] def addsOverflowFlag (w : W) (x y : Nat) : Bool :=
  let m := w.modulus
  let h := w.half
  let a := x % m
  let b := y % m
  let s := (a + b) % m
  Bool.beq (Nat.ble h a) (Nat.ble h b) && !(Bool.beq (Nat.ble h s) (Nat.ble h a))

/-- A64 `subs` Borrow condition `!C` (`b.cc` / `b.lo` traps) iff unsigned `a%m < b%m`. -/
@[inline] def subsBorrowFlag (w : W) (x y : Nat) : Bool :=
  natBlt (x % w.modulus) (y % w.modulus)

/-- A64 `subs` Overflow flag `V = 1` iff signed subtraction overflowed (`b.vs` traps). -/
@[inline] def subsOverflowFlag (w : W) (x y : Nat) : Bool :=
  let m := w.modulus
  let h := w.half
  let a := x % m
  let b := y % m
  let d := (a + m - b) % m
  !(Bool.beq (Nat.ble h a) (Nat.ble h b)) && !(Bool.beq (Nat.ble h d) (Nat.ble h a))

/-- Operational model of A64 `adds` + `b.cs` (unsigned) or `b.vs` (signed) to out-of-line `brk`. -/
@[inline] def evalA64AddsTrap (sg : Sg) (w : W) (x y : Nat) (s : CoreTrace) : Step Val CoreTrace :=
  let trapCond := match sg with | .U => addsCarryFlag w x y | .S => addsOverflowFlag w x y
  if trapCond then .Trap .Overflow
  else .Next [.Word w (((x % w.modulus) + (y % w.modulus)) % w.modulus)] s

/-- Operational model of A64 `subs` + `b.cc` (unsigned) or `b.vs` (signed) to out-of-line `brk`. -/
@[inline] def evalA64SubsTrap (sg : Sg) (w : W) (x y : Nat) (s : CoreTrace) : Step Val CoreTrace :=
  let trapCond := match sg with | .U => subsBorrowFlag w x y | .S => subsOverflowFlag w x y
  if trapCond then .Trap .Overflow
  else .Next [.Word w (((x % w.modulus) + w.modulus - (y % w.modulus)) % w.modulus)] s

/-- **Checked Unsigned `adds` + `b.cs` Soundness**:
    A64 `adds` followed by `b.cs trap_stub` has the EXACT same trap/result semantics as
    Core `evalChkBin .Add .U w` for every width `w` and all inputs `x, y`! -/
theorem a64_adds_u_bcs_sound (w : W) (x y : Nat) (s : CoreTrace) :
    evalA64AddsTrap .U w x y s = evalChkBin .Add .U w x y .Stuck s := by
  simp only [evalA64AddsTrap, addsCarryFlag, evalChkBin]
  by_cases hLt : (x % w.modulus) + (y % w.modulus) < w.modulus
  · have hC : Nat.ble w.modulus (x % w.modulus + y % w.modulus) = false := natBle_eq_false hLt
    have hBlt : natBlt (x % w.modulus + y % w.modulus) w.modulus = true := natBlt_eq_true.mpr hLt
    simp only [hC, hBlt, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hLt]
  · have hC : Nat.ble w.modulus (x % w.modulus + y % w.modulus) = true := Nat.ble_eq.mpr (by omega)
    have hBlt : natBlt (x % w.modulus + y % w.modulus) w.modulus = false := natBlt_eq_false.mpr hLt
    simp only [hC, hBlt, Bool.false_eq_true, ↓reduceIte]

/-- **Checked Signed `adds` + `b.vs` Soundness**:
    A64 `adds` followed by `b.vs trap_stub` has the EXACT same trap/result semantics as
    Core `evalChkBin .Add .S w` for every width `w` and all inputs `x, y`! -/
theorem a64_adds_s_bvs_sound (w : W) (x y : Nat) (s : CoreTrace) :
    evalA64AddsTrap .S w x y s = evalChkBin .Add .S w x y .Stuck s := by
  have hTwoHalf : w.half + w.half = w.modulus := by cases w <;> decide
  have hHalfPos : 0 < w.half := by cases w <;> decide
  have ha : x % w.modulus < w.modulus := Nat.mod_lt x (W.modulus_pos w)
  have hb : y % w.modulus < w.modulus := Nat.mod_lt y (W.modulus_pos w)
  simp only [evalA64AddsTrap, addsOverflowFlag, evalChkBin]
  let a := x % w.modulus
  let b := y % w.modulus
  let m := w.modulus
  let h := w.half
  change (if (Bool.beq (Nat.ble h a) (Nat.ble h b) && !(Bool.beq (Nat.ble h ((a + b) % m)) (Nat.ble h a))) = true
      then Step.Trap TrapKind.Overflow else Step.Next [Val.Word w ((a + b) % m)] s) =
    (if (Nat.ble h ((a + h) % m + (b + h) % m) && natBlt ((a + h) % m + (b + h) % m) (h + m)) = true
      then Step.Next [Val.Word w ((a + b) % m)] s else Step.Trap TrapKind.Overflow)
  by_cases hNegA : h ≤ a <;> by_cases hNegB : h ≤ b
  · have hBleA : Nat.ble h a = true := Nat.ble_eq.mpr hNegA
    have hBleB : Nat.ble h b = true := Nat.ble_eq.mpr hNegB
    have hSx : (a + h) % m = a - h := by
      have : a + h = (a - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hSy : (b + h) % m = b - h := by
      have : b + h = (b - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hSum : (a + b) % m = a + b - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases hOk : h ≤ a + b - m
    · have hBleS : Nat.ble h (a + b - m) = true := Nat.ble_eq.mpr hOk
      have hCore1 : Nat.ble h (a - h + (b - h)) = true := Nat.ble_eq.mpr (by omega)
      have hCore2 : natBlt (a - h + (b - h)) (h + m) = true := natBlt_eq_true.mpr (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hSum, hBleS, hCore1, hCore2]; rfl
    · have hBleS : Nat.ble h (a + b - m) = false := natBle_eq_false (by omega)
      have hCore1 : Nat.ble h (a - h + (b - h)) = false := natBle_eq_false (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hSum, hBleS, hCore1]; rfl
  · have hBleA : Nat.ble h a = true := Nat.ble_eq.mpr hNegA
    have hBleB : Nat.ble h b = false := natBle_eq_false (by omega)
    have hSx : (a + h) % m = a - h := by
      have : a + h = (a - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hSy : (b + h) % m = b + h := Nat.mod_eq_of_lt (by omega)
    have hCore1 : Nat.ble h (a - h + (b + h)) = true := Nat.ble_eq.mpr (by omega)
    have hCore2 : natBlt (a - h + (b + h)) (h + m) = true := natBlt_eq_true.mpr (by omega)
    simp only [hBleA, hBleB, hSx, hSy, hCore1, hCore2]; rfl
  · have hBleA : Nat.ble h a = false := natBle_eq_false (by omega)
    have hBleB : Nat.ble h b = true := Nat.ble_eq.mpr hNegB
    have hSx : (a + h) % m = a + h := Nat.mod_eq_of_lt (by omega)
    have hSy : (b + h) % m = b - h := by
      have : b + h = (b - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hCore1 : Nat.ble h (a + h + (b - h)) = true := Nat.ble_eq.mpr (by omega)
    have hCore2 : natBlt (a + h + (b - h)) (h + m) = true := natBlt_eq_true.mpr (by omega)
    simp only [hBleA, hBleB, hSx, hSy, hCore1, hCore2]; rfl
  · have hBleA : Nat.ble h a = false := natBle_eq_false (by omega)
    have hBleB : Nat.ble h b = false := natBle_eq_false (by omega)
    have hSx : (a + h) % m = a + h := Nat.mod_eq_of_lt (by omega)
    have hSy : (b + h) % m = b + h := Nat.mod_eq_of_lt (by omega)
    have hSum : (a + b) % m = a + b := Nat.mod_eq_of_lt (by omega)
    by_cases hOv : h ≤ a + b
    · have hBleS : Nat.ble h (a + b) = true := Nat.ble_eq.mpr hOv
      have hCore2 : natBlt (a + h + (b + h)) (h + m) = false := natBlt_eq_false.mpr (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hSum, hBleS, hCore2, Bool.and_false]; rfl
    · have hBleS : Nat.ble h (a + b) = false := natBle_eq_false (by omega)
      have hCore1 : Nat.ble h (a + h + (b + h)) = true := Nat.ble_eq.mpr (by omega)
      have hCore2 : natBlt (a + h + (b + h)) (h + m) = true := natBlt_eq_true.mpr (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hSum, hBleS, hCore1, hCore2]; rfl

/-- **Checked Unsigned `subs` + `b.cc` Soundness**:
    A64 `subs` followed by `b.cc trap_stub` has the EXACT same semantics as `evalChkBin .Sub .U w`! -/
theorem a64_subs_u_bcc_sound (w : W) (x y : Nat) (s : CoreTrace) :
    evalA64SubsTrap .U w x y s = evalChkBin .Sub .U w x y .Stuck s := by
  have ha : x % w.modulus < w.modulus := Nat.mod_lt x (W.modulus_pos w)
  have hb : y % w.modulus < w.modulus := Nat.mod_lt y (W.modulus_pos w)
  simp only [evalA64SubsTrap, subsBorrowFlag, evalChkBin]
  by_cases hLt : x % w.modulus < y % w.modulus
  · have hB : natBlt (x % w.modulus) (y % w.modulus) = true := natBlt_eq_true.mpr hLt
    have hLe : Nat.ble (y % w.modulus) (x % w.modulus) = false := natBle_eq_false hLt
    simp only [hB, hLe, Bool.false_eq_true, ↓reduceIte]
  · have hB : natBlt (x % w.modulus) (y % w.modulus) = false := natBlt_eq_false.mpr hLt
    have hLe : Nat.ble (y % w.modulus) (x % w.modulus) = true := Nat.ble_eq.mpr (by omega)
    have hDiff : (x % w.modulus + w.modulus - y % w.modulus) % w.modulus =
        x % w.modulus - y % w.modulus := by
      have : x % w.modulus + w.modulus - y % w.modulus = (x % w.modulus - y % w.modulus) + w.modulus := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hB, hLe, hDiff, Bool.false_eq_true, ↓reduceIte]

/-- **Checked Signed `subs` + `b.vs` Soundness**:
    A64 `subs` followed by `b.vs trap_stub` has the EXACT same semantics as `evalChkBin .Sub .S w`! -/
theorem a64_subs_s_bvs_sound (w : W) (x y : Nat) (s : CoreTrace) :
    evalA64SubsTrap .S w x y s = evalChkBin .Sub .S w x y .Stuck s := by
  have hTwoHalf : w.half + w.half = w.modulus := by cases w <;> decide
  have hHalfPos : 0 < w.half := by cases w <;> decide
  have ha : x % w.modulus < w.modulus := Nat.mod_lt x (W.modulus_pos w)
  have hb : y % w.modulus < w.modulus := Nat.mod_lt y (W.modulus_pos w)
  simp only [evalA64SubsTrap, subsOverflowFlag, evalChkBin]
  let a := x % w.modulus
  let b := y % w.modulus
  let m := w.modulus
  let h := w.half
  change (if (!(Bool.beq (Nat.ble h a) (Nat.ble h b)) && !(Bool.beq (Nat.ble h ((a + m - b) % m)) (Nat.ble h a))) = true
      then Step.Trap TrapKind.Overflow else Step.Next [Val.Word w ((a + m - b) % m)] s) =
    (if (Nat.ble ((b + h) % m) ((a + h) % m + h) && natBlt ((a + h) % m + h) ((b + h) % m + m)) = true
      then Step.Next [Val.Word w ((a + m - b) % m)] s else Step.Trap TrapKind.Overflow)
  by_cases hNegA : h ≤ a <;> by_cases hNegB : h ≤ b
  · have hBleA : Nat.ble h a = true := Nat.ble_eq.mpr hNegA
    have hBleB : Nat.ble h b = true := Nat.ble_eq.mpr hNegB
    have hSx : (a + h) % m = a - h := by
      have : a + h = (a - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hSy : (b + h) % m = b - h := by
      have : b + h = (b - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hC1 : Nat.ble (b - h) (a - h + h) = true := Nat.ble_eq.mpr (by omega)
    have hC2 : natBlt (a - h + h) (b - h + m) = true := natBlt_eq_true.mpr (by omega)
    simp only [hBleA, hBleB, hSx, hSy, hC1, hC2]; rfl
  · have hBleA : Nat.ble h a = true := Nat.ble_eq.mpr hNegA
    have hBleB : Nat.ble h b = false := natBle_eq_false (by omega)
    have hSx : (a + h) % m = a - h := by
      have : a + h = (a - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hSy : (b + h) % m = b + h := Nat.mod_eq_of_lt (by omega)
    have hDiff : (a + m - b) % m = a - b := by
      have : a + m - b = (a - b) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases hOk : h ≤ a - b
    · have hBleD : Nat.ble h (a - b) = true := Nat.ble_eq.mpr hOk
      have hC1 : Nat.ble (b + h) (a - h + h) = true := Nat.ble_eq.mpr (by omega)
      have hC2 : natBlt (a - h + h) (b + h + m) = true := natBlt_eq_true.mpr (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hDiff, hBleD, hC1, hC2]; rfl
    · have hBleD : Nat.ble h (a - b) = false := natBle_eq_false (by omega)
      have hC1 : Nat.ble (b + h) (a - h + h) = false := natBle_eq_false (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hDiff, hBleD, hC1]; rfl
  · have hBleA : Nat.ble h a = false := natBle_eq_false (by omega)
    have hBleB : Nat.ble h b = true := Nat.ble_eq.mpr hNegB
    have hSx : (a + h) % m = a + h := Nat.mod_eq_of_lt (by omega)
    have hSy : (b + h) % m = b - h := by
      have : b + h = (b - h) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hDiff : (a + m - b) % m = a + m - b := Nat.mod_eq_of_lt (by omega)
    by_cases hOv : h ≤ a + m - b
    · have hBleD : Nat.ble h (a + m - b) = true := Nat.ble_eq.mpr hOv
      have hC2 : natBlt (a + h + h) (b - h + m) = false := natBlt_eq_false.mpr (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hDiff, hBleD, hC2, Bool.and_false]; rfl
    · have hBleD : Nat.ble h (a + m - b) = false := natBle_eq_false (by omega)
      have hC1 : Nat.ble (b - h) (a + h + h) = true := Nat.ble_eq.mpr (by omega)
      have hC2 : natBlt (a + h + h) (b - h + m) = true := natBlt_eq_true.mpr (by omega)
      simp only [hBleA, hBleB, hSx, hSy, hDiff, hBleD, hC1, hC2]; rfl
  · have hBleA : Nat.ble h a = false := natBle_eq_false (by omega)
    have hBleB : Nat.ble h b = false := natBle_eq_false (by omega)
    have hSx : (a + h) % m = a + h := Nat.mod_eq_of_lt (by omega)
    have hSy : (b + h) % m = b + h := Nat.mod_eq_of_lt (by omega)
    have hC1 : Nat.ble (b + h) (a + h + h) = true := Nat.ble_eq.mpr (by omega)
    have hC2 : natBlt (a + h + h) (b + h + m) = true := natBlt_eq_true.mpr (by omega)
    simp only [hBleA, hBleB, hSx, hSy, hC1, hC2]; rfl

/-- Value-level selection rules for `adds` and `subs` (64-bit and 32-bit). -/
def rule_adds64_sel : Rule :=
  { lhs := patBin .Add .W64 (.Var 0) (.Var 1), rhs := patExt2 keyA64Adds64 (.Var 0) (.Var 1) }

theorem rule_adds64_sel_valid : rule_valid a64SymEnv rule_adds64_sel := by
  intro env _
  simp only [rule_adds64_sel, patBin, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some _ =>
  cases env.get 1 with | none => rfl | some _ => rfl

def rule_subs64_sel : Rule :=
  { lhs := patBin .Sub .W64 (.Var 0) (.Var 1), rhs := patExt2 keyA64Subs64 (.Var 0) (.Var 1) }

theorem rule_subs64_sel_valid : rule_valid a64SymEnv rule_subs64_sel := by
  intro env _
  simp only [rule_subs64_sel, patBin, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some _ =>
  cases env.get 1 with | none => rfl | some _ => rfl

def rule_adds32_sel : Rule :=
  { lhs := patBin .Add .W32 (.Var 0) (.Var 1), rhs := patExt2 keyA64Adds32 (.Var 0) (.Var 1) }

theorem rule_adds32_sel_valid : rule_valid a64SymEnv rule_adds32_sel := by
  intro env _
  simp only [rule_adds32_sel, patBin, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some _ =>
  cases env.get 1 with | none => rfl | some _ => rfl

def rule_subs32_sel : Rule :=
  { lhs := patBin .Sub .W32 (.Var 0) (.Var 1), rhs := patExt2 keyA64Subs32 (.Var 0) (.Var 1) }

theorem rule_subs32_sel_valid : rule_valid a64SymEnv rule_subs32_sel := by
  intro env _
  simp only [rule_subs32_sel, patBin, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some _ =>
  cases env.get 1 with | none => rfl | some _ => rfl

/-! ## 8. Load / Store Addressing & Offset-Folding Rules -/

/-- Fold `add(base, off)` into A64 `[base, #off]` load/store addressing mode (`ldr`/`str`). -/
def rule_addr_off_sel : Rule :=
  { lhs := patBin .Add .W64 (.Var 0) (.Var 1), rhs := patExt2 keyA64AddrOff (.Var 0) (.Var 1) }

theorem rule_addr_off_sel_valid : rule_valid a64SymEnv rule_addr_off_sel := by
  intro env _
  simp only [rule_addr_off_sel, patBin, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some _ =>
  cases env.get 1 with | none => rfl | some _ => rfl

/-- Fold `add(base, shl(idx, scale))` into A64 register-offset addressing `[base, idx, lsl #scale]`. -/
def rule_addr_scaled_sel : Rule :=
  { lhs := patBin .Add .W64 (.Var 0) (patBin .Shl .W64 (.Var 1) (.Var 2)),
    rhs := patExt3 keyA64AddrScale (.Var 0) (.Var 1) (.Var 2) }

theorem rule_addr_scaled_sel_valid : rule_valid a64SymEnv rule_addr_scaled_sel := by
  intro env _
  simp only [rule_addr_scaled_sel, patBin, patExt3, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some b =>
  cases env.get 1 with | none => rfl | some idx =>
  cases env.get 2 with | none => rfl | some sh =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64AddrScale]
  change some (((b % W.W64.modulus) + ((Nat.shiftLeft (idx % W.W64.modulus) (sh % 64)) % W.W64.modulus) % W.W64.modulus) % W.W64.modulus) =
    some (((b % W.W64.modulus) + (Nat.shiftLeft (idx % W.W64.modulus) (sh % 64)) % W.W64.modulus) % W.W64.modulus)
  rw [Nat.mod_mod]

/-- Fold zero offset `[addr_off(base, 0)]` away for masked base addresses. -/
def rule_addr_zero_fold : Rule :=
  { lhs := patExt2 keyA64AddrOff (patBin .Add .W64 (.Var 0) (.Var 1)) (.Lit 0),
    rhs := patBin .Add .W64 (.Var 0) (.Var 1) }

theorem rule_addr_zero_fold_valid : rule_valid a64SymEnv rule_addr_zero_fold := by
  intro env _
  simp only [rule_addr_zero_fold, patBin, patExt2, sym_eval, sym_eval_list]
  cases env.get 0 with | none => rfl | some x =>
  cases env.get 1 with | none => rfl | some y =>
  simp only [symEvalOp, evalWrapBin, a64SymEnv, a64ExtEval, keyA64AddrOff]
  change some ((((x % W.W64.modulus + y % W.W64.modulus) % W.W64.modulus) % W.W64.modulus + 0 % W.W64.modulus) % W.W64.modulus) =
    some ((x % W.W64.modulus + y % W.W64.modulus) % W.W64.modulus)
  rw [Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]

/-! ## 9. `k_clz` / `rbit` / `crc32` / `crc32c` Extension-Op Selection Rules -/

/-- `std::num::clz64_def(x) == a64::k_clz(x)`. -/
def rule_sel_clz64 : Rule :=
  { lhs := patExt1 keyCoreClz64 (.Var 0), rhs := patExt1 keyA64Clz64 (.Var 0) }

theorem rule_sel_clz64_valid : rule_valid a64SymEnv rule_sel_clz64 := by
  intro env _
  simp only [rule_sel_clz64, patExt1, sym_eval, sym_eval_list]
  cases env.get 0 <;> rfl

/-- 32-bit `clz w_d, w_n` selection rule. -/
def rule_sel_clz32 : Rule :=
  { lhs := patExt1 keyCoreClz32 (.Var 0), rhs := patExt1 keyA64Clz32 (.Var 0) }

theorem rule_sel_clz32_valid : rule_valid a64SymEnv rule_sel_clz32 := by
  intro env _
  simp only [rule_sel_clz32, patExt1, sym_eval, sym_eval_list]
  cases env.get 0 <;> rfl

/-- 64-bit `rbit x_d, x_n` selection rule. -/
def rule_sel_rbit64 : Rule :=
  { lhs := patExt1 keyCoreRbit64 (.Var 0), rhs := patExt1 keyA64Rbit64 (.Var 0) }

theorem rule_sel_rbit64_valid : rule_valid a64SymEnv rule_sel_rbit64 := by
  intro env _
  simp only [rule_sel_rbit64, patExt1, sym_eval, sym_eval_list]
  cases env.get 0 <;> rfl

/-- 32-bit `rbit w_d, w_n` selection rule. -/
def rule_sel_rbit32 : Rule :=
  { lhs := patExt1 keyCoreRbit32 (.Var 0), rhs := patExt1 keyA64Rbit32 (.Var 0) }

theorem rule_sel_rbit32_valid : rule_valid a64SymEnv rule_sel_rbit32 := by
  intro env _
  simp only [rule_sel_rbit32, patExt1, sym_eval, sym_eval_list]
  cases env.get 0 <;> rfl

/-- IEEE 802.3 `crc32{b,h,w,x}` selection rule for all four widths `W8..W64`. -/
def rule_sel_crc32 (w : W) : Rule :=
  { lhs := patExt2 (keyCoreCrc32 w) (.Var 0) (.Var 1),
    rhs := patExt2 (keyA64Crc32 w) (.Var 0) (.Var 1) }

theorem rule_sel_crc32_valid (w : W) : rule_valid a64SymEnv (rule_sel_crc32 w) := by
  intro env _
  cases w <;>
    (simp only [rule_sel_crc32, keyCoreCrc32, keyA64Crc32, patExt2, sym_eval, sym_eval_list];
     cases env.get 0 with | none => rfl | some _ => cases env.get 1 <;> rfl)

/-- Castagnoli `crc32c{b,h,w,x}` selection rule for all four widths `W8..W64`. -/
def rule_sel_crc32c (w : W) : Rule :=
  { lhs := patExt2 (keyCoreCrc32c w) (.Var 0) (.Var 1),
    rhs := patExt2 (keyA64Crc32c w) (.Var 0) (.Var 1) }

theorem rule_sel_crc32c_valid (w : W) : rule_valid a64SymEnv (rule_sel_crc32c w) := by
  intro env _
  cases w <;>
    (simp only [rule_sel_crc32c, keyCoreCrc32c, keyA64Crc32c, patExt2, sym_eval, sym_eval_list];
     cases env.get 0 with | none => rfl | some _ => cases env.get 1 <;> rfl)

/-! ## 10. Verified A64 Rule Library Bundle -/

/-- Canonical verified A64 instruction-selection & algebraic rewrite rule library. -/
def a64RuleLibrary : List Rule :=
  [ rule_add_comm .W64, rule_add_comm .W32,
    rule_mul_comm .W64, rule_mul_comm .W32,
    rule_sub_self .W64, rule_sub_self .W32,
    rule_mul_zero .W64, rule_mul_zero .W32,
    rule_add_zero .W64, rule_sub_zero .W64, rule_mul_one .W64,
    rule_mul_pow2_is_shl .W64 1, rule_mul_pow2_is_shl .W64 2, rule_mul_pow2_is_shl .W64 3,
    rule_madd64_sel, rule_msub64_sel, rule_madd32_sel, rule_msub32_sel,
    rule_and_comm .W64, rule_or_comm .W64, rule_xor_comm .W64,
    rule_xor_self .W64, rule_and_self .W64,
    rule_bic64_sel, rule_orn64_sel, rule_eon64_sel, rule_bic32_sel,
    rule_shl_zero .W64, rule_lshr_zero .W64,
    rule_udiv_pow2_is_lshr .W64 3, rule_urem_pow2_is_and .W64 3,
    rule_adds64_sel, rule_subs64_sel, rule_adds32_sel, rule_subs32_sel,
    rule_addr_off_sel, rule_addr_scaled_sel, rule_addr_zero_fold,
    rule_sel_clz64, rule_sel_clz32, rule_sel_rbit64, rule_sel_rbit32,
    rule_sel_crc32 .W8, rule_sel_crc32 .W16, rule_sel_crc32 .W32, rule_sel_crc32 .W64,
    rule_sel_crc32c .W8, rule_sel_crc32c .W16, rule_sel_crc32c .W32, rule_sel_crc32c .W64 ]

/-- Every rule in `a64RuleLibrary` is machine-checked `rule_valid a64SymEnv`. -/
theorem a64RuleLibrary_all_valid :
    ∀ r, r ∈ a64RuleLibrary → rule_valid a64SymEnv r := by
  intro r hMem
  simp only [a64RuleLibrary, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rule_add_comm_valid .W64
  · exact rule_add_comm_valid .W32
  · exact rule_mul_comm_valid .W64
  · exact rule_mul_comm_valid .W32
  · exact rule_sub_self_valid .W64
  · exact rule_sub_self_valid .W32
  · exact rule_mul_zero_valid .W64
  · exact rule_mul_zero_valid .W32
  · exact rule_add_zero_valid .W64
  · exact rule_sub_zero_valid .W64
  · exact rule_mul_one_valid .W64
  · exact rule_mul_pow2_is_shl_valid .W64 1 (by decide)
  · exact rule_mul_pow2_is_shl_valid .W64 2 (by decide)
  · exact rule_mul_pow2_is_shl_valid .W64 3 (by decide)
  · exact rule_madd64_sel_valid
  · exact rule_msub64_sel_valid
  · exact rule_madd32_sel_valid
  · exact rule_msub32_sel_valid
  · exact rule_and_comm_valid .W64
  · exact rule_or_comm_valid .W64
  · exact rule_xor_comm_valid .W64
  · exact rule_xor_self_valid .W64
  · exact rule_and_self_valid .W64
  · exact rule_bic64_sel_valid
  · exact rule_orn64_sel_valid
  · exact rule_eon64_sel_valid
  · exact rule_bic32_sel_valid
  · exact rule_shl_zero_valid .W64
  · exact rule_lshr_zero_valid .W64
  · exact rule_udiv_pow2_is_lshr_valid .W64 3 (by decide)
  · exact rule_urem_pow2_is_and_valid .W64 3 (by decide)
  · exact rule_adds64_sel_valid
  · exact rule_subs64_sel_valid
  · exact rule_adds32_sel_valid
  · exact rule_subs32_sel_valid
  · exact rule_addr_off_sel_valid
  · exact rule_addr_scaled_sel_valid
  · exact rule_addr_zero_fold_valid
  · exact rule_sel_clz64_valid
  · exact rule_sel_clz32_valid
  · exact rule_sel_rbit64_valid
  · exact rule_sel_rbit32_valid
  · exact rule_sel_crc32_valid .W8
  · exact rule_sel_crc32_valid .W16
  · exact rule_sel_crc32_valid .W32
  · exact rule_sel_crc32_valid .W64
  · exact rule_sel_crc32c_valid .W8
  · exact rule_sel_crc32c_valid .W16
  · exact rule_sel_crc32c_valid .W32
  · exact rule_sel_crc32c_valid .W64

end Machine
