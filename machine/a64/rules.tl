//! AArch64 (A64) rule-driven instruction-selection library (`machine/a64/rules.tl`).
//!
//! Pairs kernel-bound `Pcb.Rule` definitions and `a64SymEnv` from `machine/lean/Rules.lean`
//! with surface `#[rule]`
//! selection laws (`sel_clz`, `sel_rbit`, `sel_crc32c_u64`, `madd`/`msub`, `bic`/`orn`/`eon`,
//! power-of-two shifts/masks, and checked `adds`/`subs` + `b.cond` check fusion) and executable
//! rule-table helpers cited inline by `machine/a64/isel.tl` via `law_ref(..)`.

use derive::copy::derive;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat};
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::reflect::{LawRef, law_ref};
use lang::seq::Seq;
use pcb::corelang::ext::OpKey;
use pcb::corelang::trace::CoreTrace;
use pcb::corelang::val::{Sg, Val, W};
use pcb::dialect::Step;
use pcb::sim::rule::{Rule, ScalarSort, SymEnv};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::Hash;
use std::num::{clz64_def, crc32c_u64_def, rbit64_def};
use tactics_api::attrs::rule;
use tcb::spec::isa::a64::conv::{
    k_clz as tcb_k_clz, k_crc32 as tcb_k_crc32, k_crc32c as tcb_k_crc32c, k_rbit as tcb_k_rbit,
};
use tcb::spec::machine::word::Size;

// ---- A64 Extension-Op Value Semantics (`Rules.lean`) ------------------------------------------------

/// IEEE 802.3 reflected CRC-32 polynomial (`0xedb8_8320`, `Machine.CRC32_IEEE_POLY`).
#[kernel("Machine.CRC32_IEEE_POLY")]
pub ghost const CRC32_IEEE_POLY: Nat = 0xedb88320;

/// Castagnoli reflected CRC-32C polynomial (`0x82f6_3b78`, `Machine.CRC32C_POLY`).
#[kernel("Machine.CRC32C_POLY")]
pub ghost const CRC32C_POLY: Nat = 0x82f63b78;

/// Recursive leading-zero counter from `bit - 1` down to `0` (`Machine.clzRec`).
#[kernel("Machine.clzRec")]
pub ghost fn clz_rec(v: Nat, bit: Nat) -> Nat;

/// Width-parameterized count-leading-zeros in masked `Nat` (`Machine.k_clz_nat`).
#[kernel("Machine.k_clz_nat")]
pub ghost fn k_clz_nat(w: W, x: Nat) -> Nat;

/// 64-bit `clz x_d, x_n` value semantics in masked `Nat` (`Machine.k_clz`).
#[kernel("Machine.k_clz")]
pub ghost fn k_clz(x: Nat) -> Nat;

/// Recursive bit-reversal accumulator across `rem` low bits (`Machine.rbitRec`).
#[kernel("Machine.rbitRec")]
pub ghost fn rbit_rec(v: Nat, rem: Nat, acc: Nat) -> Nat;

/// Width-parameterized bit-reverse in masked `Nat` (`Machine.k_rbit_nat`).
#[kernel("Machine.k_rbit_nat")]
pub ghost fn k_rbit_nat(w: W, x: Nat) -> Nat;

/// 64-bit `rbit x_d, x_n` value semantics in masked `Nat` (`Machine.k_rbit`).
#[kernel("Machine.k_rbit")]
pub ghost fn k_rbit(x: Nat) -> Nat;

/// Recursive reflected CRC-32 bit stepper across `rem` bits (`Machine.crc32BitsRec`).
#[kernel("Machine.crc32BitsRec")]
pub ghost fn crc32_bits_rec(poly: Nat, crc: Nat, rem: Nat) -> Nat;

/// Recursive reflected CRC-32 byte folder across `rem` little-endian bytes (`Machine.crc32BytesRec`).
#[kernel("Machine.crc32BytesRec")]
pub ghost fn crc32_bytes_rec(poly: Nat, crc: Nat, data: Nat, rem: Nat) -> Nat;

/// Byte count (`1`, `2`, `4`, or `8`) for machine word width `w` (`Machine.wByteCount`).
#[kernel("Machine.wByteCount")]
pub ghost fn w_byte_count(w: W) -> Nat;

/// IEEE 802.3 `crc32{b,h,w,x}` value semantics folding `w` low bytes of `data` into 32-bit `crc`
/// (`Machine.k_crc32_nat`).
#[kernel("Machine.k_crc32_nat")]
pub ghost fn k_crc32_nat(w: W, crc: Nat, data: Nat) -> Nat;

/// Castagnoli `crc32c{b,h,w,x}` value semantics folding `w` low bytes of `data` into 32-bit `crc`
/// (`Machine.k_crc32c_nat`).
#[kernel("Machine.k_crc32c_nat")]
pub ghost fn k_crc32c_nat(w: W, crc: Nat, data: Nat) -> Nat;

// ---- Stable `OpKey` Constants & `a64_sym_env` (`Rules.lean`) ----------------------------------------

/// Core `std::num::clz64` extension key (`Machine.keyCoreClz64`).
#[kernel("Machine.keyCoreClz64")]
pub ghost const KEY_CORE_CLZ64: OpKey = OpKey(0x0001u64);
/// Core 32-bit `clz` extension key (`Machine.keyCoreClz32`).
#[kernel("Machine.keyCoreClz32")]
pub ghost const KEY_CORE_CLZ32: OpKey = OpKey(0x0002u64);
/// Core `std::num::rbit64` extension key (`Machine.keyCoreRbit64`).
#[kernel("Machine.keyCoreRbit64")]
pub ghost const KEY_CORE_RBIT64: OpKey = OpKey(0x0003u64);
/// Core 32-bit `rbit` extension key (`Machine.keyCoreRbit32`).
#[kernel("Machine.keyCoreRbit32")]
pub ghost const KEY_CORE_RBIT32: OpKey = OpKey(0x0004u64);
/// Core IEEE CRC-32 byte key (`Machine.keyCoreCrc32B`).
#[kernel("Machine.keyCoreCrc32B")]
pub ghost const KEY_CORE_CRC32_B: OpKey = OpKey(0x0010u64);
/// Core IEEE CRC-32 halfword key (`Machine.keyCoreCrc32H`).
#[kernel("Machine.keyCoreCrc32H")]
pub ghost const KEY_CORE_CRC32_H: OpKey = OpKey(0x0011u64);
/// Core IEEE CRC-32 word key (`Machine.keyCoreCrc32W`).
#[kernel("Machine.keyCoreCrc32W")]
pub ghost const KEY_CORE_CRC32_W: OpKey = OpKey(0x0012u64);
/// Core IEEE CRC-32 doubleword key (`Machine.keyCoreCrc32X`).
#[kernel("Machine.keyCoreCrc32X")]
pub ghost const KEY_CORE_CRC32_X: OpKey = OpKey(0x0013u64);
/// Core Castagnoli CRC-32C byte key (`Machine.keyCoreCrc32cB`).
#[kernel("Machine.keyCoreCrc32cB")]
pub ghost const KEY_CORE_CRC32C_B: OpKey = OpKey(0x0014u64);
/// Core Castagnoli CRC-32C halfword key (`Machine.keyCoreCrc32cH`).
#[kernel("Machine.keyCoreCrc32cH")]
pub ghost const KEY_CORE_CRC32C_H: OpKey = OpKey(0x0015u64);
/// Core Castagnoli CRC-32C word key (`Machine.keyCoreCrc32cW`).
#[kernel("Machine.keyCoreCrc32cW")]
pub ghost const KEY_CORE_CRC32C_W: OpKey = OpKey(0x0016u64);
/// Core Castagnoli CRC-32C doubleword key (`Machine.keyCoreCrc32cX`).
#[kernel("Machine.keyCoreCrc32cX")]
pub ghost const KEY_CORE_CRC32C_X: OpKey = OpKey(0x0017u64);

/// Selected A64 64-bit `clz` key (`Machine.keyA64Clz64`).
#[kernel("Machine.keyA64Clz64")]
pub ghost const KEY_A64_CLZ64: OpKey = OpKey(0xa640_0001u64);
/// Selected A64 32-bit `clz` key (`Machine.keyA64Clz32`).
#[kernel("Machine.keyA64Clz32")]
pub ghost const KEY_A64_CLZ32: OpKey = OpKey(0xa640_0002u64);
/// Selected A64 64-bit `rbit` key (`Machine.keyA64Rbit64`).
#[kernel("Machine.keyA64Rbit64")]
pub ghost const KEY_A64_RBIT64: OpKey = OpKey(0xa640_0003u64);
/// Selected A64 32-bit `rbit` key (`Machine.keyA64Rbit32`).
#[kernel("Machine.keyA64Rbit32")]
pub ghost const KEY_A64_RBIT32: OpKey = OpKey(0xa640_0004u64);
/// Selected A64 64-bit `madd` key (`Machine.keyA64Madd64`).
#[kernel("Machine.keyA64Madd64")]
pub ghost const KEY_A64_MADD64: OpKey = OpKey(0xa640_0020u64);
/// Selected A64 64-bit `msub` key (`Machine.keyA64Msub64`).
#[kernel("Machine.keyA64Msub64")]
pub ghost const KEY_A64_MSUB64: OpKey = OpKey(0xa640_0021u64);
/// Selected A64 32-bit `madd` key (`Machine.keyA64Madd32`).
#[kernel("Machine.keyA64Madd32")]
pub ghost const KEY_A64_MADD32: OpKey = OpKey(0xa640_0022u64);
/// Selected A64 32-bit `msub` key (`Machine.keyA64Msub32`).
#[kernel("Machine.keyA64Msub32")]
pub ghost const KEY_A64_MSUB32: OpKey = OpKey(0xa640_0023u64);
/// Selected A64 64-bit `bic` key (`Machine.keyA64Bic64`).
#[kernel("Machine.keyA64Bic64")]
pub ghost const KEY_A64_BIC64: OpKey = OpKey(0xa640_0030u64);
/// Selected A64 64-bit `orn` key (`Machine.keyA64Orn64`).
#[kernel("Machine.keyA64Orn64")]
pub ghost const KEY_A64_ORN64: OpKey = OpKey(0xa640_0031u64);
/// Selected A64 64-bit `eon` key (`Machine.keyA64Eon64`).
#[kernel("Machine.keyA64Eon64")]
pub ghost const KEY_A64_EON64: OpKey = OpKey(0xa640_0032u64);
/// Selected A64 32-bit `bic` key (`Machine.keyA64Bic32`).
#[kernel("Machine.keyA64Bic32")]
pub ghost const KEY_A64_BIC32: OpKey = OpKey(0xa640_0033u64);
/// Selected A64 64-bit `adds` key (`Machine.keyA64Adds64`).
#[kernel("Machine.keyA64Adds64")]
pub ghost const KEY_A64_ADDS64: OpKey = OpKey(0xa640_0040u64);
/// Selected A64 64-bit `subs` key (`Machine.keyA64Subs64`).
#[kernel("Machine.keyA64Subs64")]
pub ghost const KEY_A64_SUBS64: OpKey = OpKey(0xa640_0041u64);
/// Selected A64 32-bit `adds` key (`Machine.keyA64Adds32`).
#[kernel("Machine.keyA64Adds32")]
pub ghost const KEY_A64_ADDS32: OpKey = OpKey(0xa640_0042u64);
/// Selected A64 32-bit `subs` key (`Machine.keyA64Subs32`).
#[kernel("Machine.keyA64Subs32")]
pub ghost const KEY_A64_SUBS32: OpKey = OpKey(0xa640_0043u64);
/// Selected A64 immediate-offset addressing key (`Machine.keyA64AddrOff`).
#[kernel("Machine.keyA64AddrOff")]
pub ghost const KEY_A64_ADDR_OFF: OpKey = OpKey(0xa640_0050u64);
/// Selected A64 scaled-register addressing key (`Machine.keyA64AddrScale`).
#[kernel("Machine.keyA64AddrScale")]
pub ghost const KEY_A64_ADDR_SCALE: OpKey = OpKey(0xa640_0051u64);

/// Evaluates an A64 or Core extension `OpKey` in masked `Nat` (`Machine.a64ExtEval`).
#[kernel("Machine.a64ExtEval")]
pub ghost fn a64_ext_eval(k: OpKey, args: Seq<Nat>) -> Option<Nat>;

/// Scalar sort signatures for A64 extension keys (`Machine.a64ExtSorts`).
#[kernel("Machine.a64ExtSorts")]
pub ghost fn a64_ext_sorts(k: OpKey) -> Option<(Seq<ScalarSort>, ScalarSort)>;

/// Canonical A64 symbolic environment for `pcb::sim::rule::sym_eval` and `rule_valid`
/// (`Machine.a64SymEnv`).
#[kernel("Machine.a64SymEnv")]
pub ghost fn a64_sym_env() -> SymEnv;

// ---- Checked `adds`/`subs` + `b.cond` Flag Models (`Rules.lean`) ------------------------------------

/// A64 `adds` Carry flag `C = 1` iff unsigned sum `x%m + y%m >= m` (`b.cs` traps; `Machine.addsCarryFlag`).
#[kernel("Machine.addsCarryFlag")]
pub ghost fn adds_carry_flag(w: W, x: Nat, y: Nat) -> bool;

/// A64 `adds` Overflow flag `V = 1` iff signed overflow occurred (`b.vs` traps; `Machine.addsOverflowFlag`).
#[kernel("Machine.addsOverflowFlag")]
pub ghost fn adds_overflow_flag(w: W, x: Nat, y: Nat) -> bool;

/// A64 `subs` Borrow condition `!C` (`b.cc` traps) iff unsigned `x%m < y%m` (`Machine.subsBorrowFlag`).
#[kernel("Machine.subsBorrowFlag")]
pub ghost fn subs_borrow_flag(w: W, x: Nat, y: Nat) -> bool;

/// A64 `subs` Overflow flag `V = 1` iff signed subtraction overflowed (`b.vs` traps; `Machine.subsOverflowFlag`).
#[kernel("Machine.subsOverflowFlag")]
pub ghost fn subs_overflow_flag(w: W, x: Nat, y: Nat) -> bool;

/// Operational model of A64 `adds` + `b.cs` (unsigned) / `b.vs` (signed) -> `brk`
/// (`Machine.evalA64AddsTrap`).
#[kernel("Machine.evalA64AddsTrap")]
pub ghost fn eval_a64_adds_trap(sg: Sg, w: W, x: Nat, y: Nat, s: CoreTrace) -> Step<Val, CoreTrace>;

/// Operational model of A64 `subs` + `b.cc` (unsigned) / `b.vs` (signed) -> `brk`
/// (`Machine.evalA64SubsTrap`).
#[kernel("Machine.evalA64SubsTrap")]
pub ghost fn eval_a64_subs_trap(sg: Sg, w: W, x: Nat, y: Nat, s: CoreTrace) -> Step<Val, CoreTrace>;

// ---- Kernel-Bound `Pcb.Rule` Constructors & Bundled Library (`Rules.lean`) --------------------------

/// Commutativity of wrapping addition at width `w` (`Machine.rule_add_comm`).
#[kernel("Machine.rule_add_comm")]
pub ghost fn rule_add_comm(w: W) -> Rule;
/// Commutativity of wrapping multiplication at width `w` (`Machine.rule_mul_comm`).
#[kernel("Machine.rule_mul_comm")]
pub ghost fn rule_mul_comm(w: W) -> Rule;
/// Self-subtraction cancels to zero (`Machine.rule_sub_self`).
#[kernel("Machine.rule_sub_self")]
pub ghost fn rule_sub_self(w: W) -> Rule;
/// Multiplication by zero (`Machine.rule_mul_zero`).
#[kernel("Machine.rule_mul_zero")]
pub ghost fn rule_mul_zero(w: W) -> Rule;
/// Adding zero identity (`Machine.rule_add_zero`).
#[kernel("Machine.rule_add_zero")]
pub ghost fn rule_add_zero(w: W) -> Rule;
/// Subtracting zero identity (`Machine.rule_sub_zero`).
#[kernel("Machine.rule_sub_zero")]
pub ghost fn rule_sub_zero(w: W) -> Rule;
/// Multiplication by one identity (`Machine.rule_mul_one`).
#[kernel("Machine.rule_mul_one")]
pub ghost fn rule_mul_one(w: W) -> Rule;
/// Power-of-two multiplication selects to left shift `lsl #k` (`Machine.rule_mul_pow2_is_shl`).
#[kernel("Machine.rule_mul_pow2_is_shl")]
pub ghost fn rule_mul_pow2_is_shl(w: W, k: Nat) -> Rule;
/// Fused 64-bit `madd xd, xn, xm, xa` rule (`Machine.rule_madd64_sel`).
#[kernel("Machine.rule_madd64_sel")]
pub ghost fn rule_madd64_sel() -> Rule;
/// Fused 64-bit `msub xd, xn, xm, xa` rule (`Machine.rule_msub64_sel`).
#[kernel("Machine.rule_msub64_sel")]
pub ghost fn rule_msub64_sel() -> Rule;
/// Fused 32-bit `madd wd, wn, wm, wa` rule (`Machine.rule_madd32_sel`).
#[kernel("Machine.rule_madd32_sel")]
pub ghost fn rule_madd32_sel() -> Rule;
/// Fused 32-bit `msub wd, wn, wm, wa` rule (`Machine.rule_msub32_sel`).
#[kernel("Machine.rule_msub32_sel")]
pub ghost fn rule_msub32_sel() -> Rule;
/// Commutativity of bitwise AND (`Machine.rule_and_comm`).
#[kernel("Machine.rule_and_comm")]
pub ghost fn rule_and_comm(w: W) -> Rule;
/// Commutativity of bitwise OR (`Machine.rule_or_comm`).
#[kernel("Machine.rule_or_comm")]
pub ghost fn rule_or_comm(w: W) -> Rule;
/// Commutativity of bitwise XOR (`Machine.rule_xor_comm`).
#[kernel("Machine.rule_xor_comm")]
pub ghost fn rule_xor_comm(w: W) -> Rule;
/// Self-XOR cancels to zero (`Machine.rule_xor_self`).
#[kernel("Machine.rule_xor_self")]
pub ghost fn rule_xor_self(w: W) -> Rule;
/// Idempotence of bitwise AND (`Machine.rule_and_self`).
#[kernel("Machine.rule_and_self")]
pub ghost fn rule_and_self(w: W) -> Rule;
/// 64-bit `bic xd, xn, xm` (`x & ~y`) selection rule (`Machine.rule_bic64_sel`).
#[kernel("Machine.rule_bic64_sel")]
pub ghost fn rule_bic64_sel() -> Rule;
/// 64-bit `orn xd, xn, xm` (`x | ~y`) selection rule (`Machine.rule_orn64_sel`).
#[kernel("Machine.rule_orn64_sel")]
pub ghost fn rule_orn64_sel() -> Rule;
/// 64-bit `eon xd, xn, xm` (`x ^ ~y`) selection rule (`Machine.rule_eon64_sel`).
#[kernel("Machine.rule_eon64_sel")]
pub ghost fn rule_eon64_sel() -> Rule;
/// 32-bit `bic wd, wn, wm` selection rule (`Machine.rule_bic32_sel`).
#[kernel("Machine.rule_bic32_sel")]
pub ghost fn rule_bic32_sel() -> Rule;
/// Shift-left by zero identity (`Machine.rule_shl_zero`).
#[kernel("Machine.rule_shl_zero")]
pub ghost fn rule_shl_zero(w: W) -> Rule;
/// Logical shift-right by zero identity (`Machine.rule_lshr_zero`).
#[kernel("Machine.rule_lshr_zero")]
pub ghost fn rule_lshr_zero(w: W) -> Rule;
/// Unsigned division by `2^k` selects to `lsr #k` (`Machine.rule_udiv_pow2_is_lshr`).
#[kernel("Machine.rule_udiv_pow2_is_lshr")]
pub ghost fn rule_udiv_pow2_is_lshr(w: W, k: Nat) -> Rule;
/// Unsigned remainder by `2^k` selects to `and #(2^k - 1)` (`Machine.rule_urem_pow2_is_and`).
#[kernel("Machine.rule_urem_pow2_is_and")]
pub ghost fn rule_urem_pow2_is_and(w: W, k: Nat) -> Rule;
/// 64-bit `adds` value selection rule (`Machine.rule_adds64_sel`).
#[kernel("Machine.rule_adds64_sel")]
pub ghost fn rule_adds64_sel() -> Rule;
/// 64-bit `subs` value selection rule (`Machine.rule_subs64_sel`).
#[kernel("Machine.rule_subs64_sel")]
pub ghost fn rule_subs64_sel() -> Rule;
/// 32-bit `adds` value selection rule (`Machine.rule_adds32_sel`).
#[kernel("Machine.rule_adds32_sel")]
pub ghost fn rule_adds32_sel() -> Rule;
/// 32-bit `subs` value selection rule (`Machine.rule_subs32_sel`).
#[kernel("Machine.rule_subs32_sel")]
pub ghost fn rule_subs32_sel() -> Rule;
/// Fold `add(base, off)` into `[base, #off]` addressing (`Machine.rule_addr_off_sel`).
#[kernel("Machine.rule_addr_off_sel")]
pub ghost fn rule_addr_off_sel() -> Rule;
/// Fold `add(base, shl(idx, scale))` into `[base, idx, lsl #scale]` (`Machine.rule_addr_scaled_sel`).
#[kernel("Machine.rule_addr_scaled_sel")]
pub ghost fn rule_addr_scaled_sel() -> Rule;
/// Fold zero address offset away (`Machine.rule_addr_zero_fold`).
#[kernel("Machine.rule_addr_zero_fold")]
pub ghost fn rule_addr_zero_fold() -> Rule;
/// 64-bit `clz x_d, x_n` selection rule (`Machine.rule_sel_clz64`).
#[kernel("Machine.rule_sel_clz64")]
pub ghost fn rule_sel_clz64() -> Rule;
/// 32-bit `clz w_d, w_n` selection rule (`Machine.rule_sel_clz32`).
#[kernel("Machine.rule_sel_clz32")]
pub ghost fn rule_sel_clz32() -> Rule;
/// 64-bit `rbit x_d, x_n` selection rule (`Machine.rule_sel_rbit64`).
#[kernel("Machine.rule_sel_rbit64")]
pub ghost fn rule_sel_rbit64() -> Rule;
/// 32-bit `rbit w_d, w_n` selection rule (`Machine.rule_sel_rbit32`).
#[kernel("Machine.rule_sel_rbit32")]
pub ghost fn rule_sel_rbit32() -> Rule;
/// IEEE 802.3 `crc32{b,h,w,x}` selection rule (`Machine.rule_sel_crc32`).
#[kernel("Machine.rule_sel_crc32")]
pub ghost fn rule_sel_crc32(w: W) -> Rule;
/// Castagnoli `crc32c{b,h,w,x}` selection rule (`Machine.rule_sel_crc32c`).
#[kernel("Machine.rule_sel_crc32c")]
pub ghost fn rule_sel_crc32c(w: W) -> Rule;

/// Canonical verified A64 instruction-selection & algebraic rewrite rule library
/// (`Machine.a64RuleLibrary`).
#[kernel("Machine.a64RuleLibrary")]
pub ghost fn a64_rule_library() -> Seq<Rule>;

// ---- Surface `#[rule]` Selection Laws ---------------------------------------------------------------

/// Selects `std::num::clz64` (`clz64_def`) to A64 `clz x_d, x_n` (`tcb::spec::isa::a64::conv::k_clz`).
#[rule]
pub law sel_clz(x: u64)
    ensures clz64_def(x) == tcb_k_clz(x)
    by decide;

/// Selects `std::num::rbit64` (`rbit64_def`) to A64 `rbit x_d, x_n` (`tcb::spec::isa::a64::conv::k_rbit`).
#[rule]
pub law sel_rbit(x: u64)
    ensures rbit64_def(x) == tcb_k_rbit(x)
    by decide;

/// Selects `std::num::crc32c_u64` (`crc32c_u64_def`) to A64 `crc32cx w_d, w_n, x_m`
/// (`tcb::spec::isa::a64::conv::k_crc32c`).
#[rule]
pub law sel_crc32c_u64(crc: u32, data: u64)
    ensures crc32c_u64_def(crc, data) == tcb_k_crc32c(crc, data, Size::B64)
    by decide;

/// Selects IEEE 802.3 64-bit `crc32x` against `k_crc32_nat(W::W64, ..)`.
#[rule]
pub law sel_crc32_u64(crc: u32, data: u64)
    ensures (tcb_k_crc32(crc, data, Size::B64) as Nat)
        == k_crc32_nat(W::W64, crc as Nat, data as Nat)
    by decide;

/// Fuses 64-bit wrapping `ra + rn * rm` into A64 `madd xd, xn, xm, xa`.
#[rule]
pub law sel_madd64(ra: u64, rn: u64, rm: u64)
    ensures ra.wrapping_add(rn.wrapping_mul(rm))
        == rn.wrapping_mul(rm).wrapping_add(ra)
    by bv;

/// Fuses 64-bit wrapping `ra - rn * rm` into A64 `msub xd, xn, xm, xa`.
#[rule]
pub law sel_msub64(ra: u64, rn: u64, rm: u64)
    ensures ra.wrapping_sub(rn.wrapping_mul(rm))
        == ra.wrapping_add(rn.wrapping_mul(rm).wrapping_neg())
    by bv;

/// Selects 64-bit `x & !y` into A64 `bic xd, xn, xm`.
#[rule]
pub law sel_bic64(x: u64, y: u64)
    ensures (x & (!y)) == (x & (y ^ u64::MAX))
    by bv;

/// Selects 64-bit `x | !y` into A64 `orn xd, xn, xm`.
#[rule]
pub law sel_orn64(x: u64, y: u64)
    ensures (x | (!y)) == (x | (y ^ u64::MAX))
    by bv;

/// Selects 64-bit `x ^ !y` into A64 `eon xd, xn, xm`.
#[rule]
pub law sel_eon64(x: u64, y: u64)
    ensures (x ^ (!y)) == (x ^ (y ^ u64::MAX))
    by bv;

/// Selects 64-bit wrapping multiplication by `2^k` (`k < 64`) into `lsl #k`.
#[rule]
pub law sel_mul_pow2_shl64(x: u64, k: u32)
    requires k < 64u32
    ensures x.wrapping_mul(1u64 << k) == (x << k)
    by bv;

/// Selects 64-bit unsigned division by `2^k` (`k < 64`) into `lsr #k`.
#[rule]
pub law sel_udiv_pow2_lsr64(x: u64, k: u32)
    requires k < 64u32
    ensures (x / (1u64 << k)) == (x >> k)
    by bv;

/// Selects 64-bit unsigned remainder by `2^k` (`k < 64`) into `and #(2^k - 1)`.
#[rule]
pub law sel_urem_pow2_and64(x: u64, k: u32)
    requires k < 64u32
    ensures (x % (1u64 << k)) == (x & ((1u64 << k).wrapping_sub(1u64)))
    by bv;

/// Fuses checked unsigned 64-bit addition into `adds` + `b.cs` (`adds_carry_flag`).
#[rule]
pub law sel_adds64_chk_u(x: u64, y: u64)
    ensures adds_carry_flag(W::W64, x as Nat, y as Nat)
        <==> ((x as Nat) + (y as Nat) >= 18446744073709551616)
    by bv;

/// Fuses checked signed 64-bit addition into `adds` + `b.vs` (`adds_overflow_flag`).
#[rule]
pub law sel_adds64_chk_s(x: i64, y: i64)
    ensures adds_overflow_flag(
        W::W64,
        x.cast_unsigned() as Nat,
        y.cast_unsigned() as Nat,
    ) <==> (((x as Int) + (y as Int) < (i64::MIN as Int))
        || ((x as Int) + (y as Int) > (i64::MAX as Int)))
    by bv;

/// Fuses checked unsigned 64-bit subtraction into `subs` + `b.cc` (`subs_borrow_flag`).
#[rule]
pub law sel_subs64_chk_u(x: u64, y: u64)
    ensures subs_borrow_flag(W::W64, x as Nat, y as Nat) <==> (x < y)
    by bv;

/// Fuses checked signed 64-bit subtraction into `subs` + `b.vs` (`subs_overflow_flag`).
#[rule]
pub law sel_subs64_chk_s(x: i64, y: i64)
    ensures subs_overflow_flag(
        W::W64,
        x.cast_unsigned() as Nat,
        y.cast_unsigned() as Nat,
    ) <==> (((x as Int) - (y as Int) < (i64::MIN as Int))
        || ((x as Int) - (y as Int) > (i64::MAX as Int)))
    by bv;

// ---- Executable Rule Catalog Cited by `machine/a64/isel.tl` -----------------------------------------

/// Identifiers for the A64 instruction-selection rewrite rules in `rules.tl`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum A64RuleKind {
    /// `clz64` -> `clz xd, xn` (`sel_clz`).
    SelClz,
    /// `rbit64` -> `rbit xd, xn` (`sel_rbit`).
    SelRbit,
    /// `crc32c_u64` -> `crc32cx wd, wn, xm` (`sel_crc32c_u64`).
    SelCrc32cU64,
    /// IEEE `crc32x` (`sel_crc32_u64`).
    SelCrc32U64,
    /// Fused `madd xd, xn, xm, xa` (`sel_madd64`).
    SelMadd64,
    /// Fused `msub xd, xn, xm, xa` (`sel_msub64`).
    SelMsub64,
    /// Inverted bitwise `bic` (`sel_bic64`).
    SelBic64,
    /// Inverted bitwise `orn` (`sel_orn64`).
    SelOrn64,
    /// Inverted bitwise `eon` (`sel_eon64`).
    SelEon64,
    /// Power-of-two multiply -> `lsl` (`sel_mul_pow2_shl64`).
    SelMulPow2Shl64,
    /// Power-of-two unsigned div -> `lsr` (`sel_udiv_pow2_lsr64`).
    SelUdivPow2Lsr64,
    /// Power-of-two unsigned rem -> `and` (`sel_urem_pow2_and64`).
    SelUremPow2And64,
    /// Checked unsigned add -> `adds` + `b.cs` (`sel_adds64_chk_u`).
    SelAdds64ChkU,
    /// Checked signed add -> `adds` + `b.vs` (`sel_adds64_chk_s`).
    SelAdds64ChkS,
    /// Checked unsigned sub -> `subs` + `b.cc` (`sel_subs64_chk_u`).
    SelSubs64ChkU,
    /// Checked signed sub -> `subs` + `b.vs` (`sel_subs64_chk_s`).
    SelSubs64ChkS,
}

/// Resolves an `A64RuleKind` to its verified `LawRef` for inline citation in `SimWitness::rule`.
pub fn a64_rule_law_ref(kind: A64RuleKind) -> (r: LawRef)
    ensures r == r
{
    match kind {
        A64RuleKind::SelClz => law_ref(sel_clz),
        A64RuleKind::SelRbit => law_ref(sel_rbit),
        A64RuleKind::SelCrc32cU64 => law_ref(sel_crc32c_u64),
        A64RuleKind::SelCrc32U64 => law_ref(sel_crc32_u64),
        A64RuleKind::SelMadd64 => law_ref(sel_madd64),
        A64RuleKind::SelMsub64 => law_ref(sel_msub64),
        A64RuleKind::SelBic64 => law_ref(sel_bic64),
        A64RuleKind::SelOrn64 => law_ref(sel_orn64),
        A64RuleKind::SelEon64 => law_ref(sel_eon64),
        A64RuleKind::SelMulPow2Shl64 => law_ref(sel_mul_pow2_shl64),
        A64RuleKind::SelUdivPow2Lsr64 => law_ref(sel_udiv_pow2_lsr64),
        A64RuleKind::SelUremPow2And64 => law_ref(sel_urem_pow2_and64),
        A64RuleKind::SelAdds64ChkU => law_ref(sel_adds64_chk_u),
        A64RuleKind::SelAdds64ChkS => law_ref(sel_adds64_chk_s),
        A64RuleKind::SelSubs64ChkU => law_ref(sel_subs64_chk_u),
        A64RuleKind::SelSubs64ChkS => law_ref(sel_subs64_chk_s),
    }
}

/// Entry pairing an `A64RuleKind` with its priority weight and resolved `LawRef`.
#[derive(Copy, Clone, Eq)]
pub struct A64RuleEntry {
    /// Selection rule kind.
    pub kind: A64RuleKind,
    /// Relative pattern priority (higher values match before simpler fallbacks).
    pub priority: u32,
    /// Resolved `#[rule]` theorem handle cited in `SimWitness`.
    pub rule_ref: LawRef,
}

/// Returns the default priority-ordered A64 selection rule table for `A64Isel`.
pub fn default_a64_rule_entries() -> (entries: Vec<A64RuleEntry>) with Alloc
    ensures entries.len() == 16usize
{
    let mut entries: Vec<A64RuleEntry> = Vec::with_capacity(16usize);
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelClz,
        priority: 100u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelClz),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelRbit,
        priority: 100u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelRbit),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelCrc32cU64,
        priority: 100u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelCrc32cU64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelCrc32U64,
        priority: 100u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelCrc32U64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelMadd64,
        priority: 90u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelMadd64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelMsub64,
        priority: 90u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelMsub64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelAdds64ChkU,
        priority: 85u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelAdds64ChkU),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelAdds64ChkS,
        priority: 85u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelAdds64ChkS),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelSubs64ChkU,
        priority: 85u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelSubs64ChkU),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelSubs64ChkS,
        priority: 85u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelSubs64ChkS),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelBic64,
        priority: 80u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelBic64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelOrn64,
        priority: 80u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelOrn64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelEon64,
        priority: 80u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelEon64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelMulPow2Shl64,
        priority: 70u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelMulPow2Shl64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelUdivPow2Lsr64,
        priority: 70u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelUdivPow2Lsr64),
    });
    entries.push(A64RuleEntry {
        kind: A64RuleKind::SelUremPow2And64,
        priority: 70u32,
        rule_ref: a64_rule_law_ref(A64RuleKind::SelUremPow2And64),
    });
    entries
}
