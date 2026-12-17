//! x86-64 rule-driven instruction-selection library (`machine/x64/rules.tl`).
//!
//! Defines masked-`Nat` semantics for x86-64 extension ops (`lzcnt`, `tzcnt`, `popcnt`, `bswap`,
//! Castagnoli `crc32`), x86-64 RFLAGS overflow/carry models (`jo` / `jb` trap branches), guarded
//! `cqo`/`idiv` & `div` models, `x64_sym_env`, `pcb::sim::rule::Rule` constructors, surface
//! `#[rule]` selection laws citing `tcb::spec::isa::x64::conv::*` and `std::num::*`, and the
//! executable rule catalog cited inline by `machine/x64/isel.tl` via `law_ref(..)`.

use derive::copy::derive;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use lang::reflect::{LawRef, law_ref};
use lang::seq::Seq;
use lang::trap::TrapKind;
use pcb::corelang::ext::{ExtRef, OpKey};
use pcb::corelang::trace::CoreTrace;
use pcb::corelang::val::{Bin, Sg, Val, W};
use pcb::dialect::Step;
use pcb::radix::Radix;
use pcb::sim::rule::{Rule, ScalarSort, SymEnv, SymOp, SymPat, SymPats};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::Hash;
use std::num::{clz64_def, crc32c_u64_def, popcnt64_def};
use tactics_api::attrs::rule;
use tcb::spec::isa::x64::conv::{
    k_bswap as tcb_k_bswap, k_clz as tcb_k_clz, k_crc32c as tcb_k_crc32c, k_ctz as tcb_k_ctz,
    k_popcnt as tcb_k_popcnt,
};
use tcb::spec::machine::rtl::CRC32C_POLY as TCB_CRC32C_POLY;
use tcb::spec::machine::word::{
    Size, bswap_rec, clz_rec, crc32_bytes_rec, ctz_rec, nat_shr, popcnt_rec,
};

// ---- x86-64 Extension-Op Value Semantics (Masked `Nat`) ------------------------------------------

/// Castagnoli reflected CRC-32C polynomial (`0x82f6_3b78`) used by SSE4.2 `crc32`.
pub ghost const X64_CRC32C_POLY: Nat = TCB_CRC32C_POLY as Nat;

/// Byte count (`1`, `2`, `4`, or `8`) for machine word width `w`.
pub open(pub) ghost fn w_byte_count(w: W) -> (n: Nat)
    ensures n == 1 || n == 2 || n == 4 || n == 8
{
    match w {
        W::W8 => 1,
        W::W16 => 2,
        W::W32 => 4,
        W::W64 => 8,
    }
}

/// Width-parameterized `lzcnt` count-leading-zeros in masked `Nat`.
pub open(pub) ghost fn k_lzcnt_nat(w: W, x: Nat) -> (n: Nat)
    ensures n <= w.bits()
{
    clz_rec(x % w.modulus(), w.bits())
}

/// Width-parameterized `tzcnt` count-trailing-zeros in masked `Nat`.
pub open(pub) ghost fn k_tzcnt_nat(w: W, x: Nat) -> (n: Nat)
    ensures n <= w.bits()
{
    ctz_rec(x % w.modulus(), w.bits())
}

/// Width-parameterized `popcnt` population-count in masked `Nat`.
pub open(pub) ghost fn k_popcnt_nat(w: W, x: Nat) -> (n: Nat)
    ensures n <= w.bits()
{
    popcnt_rec(x % w.modulus(), w.bits())
}

/// Width-parameterized `bswap` byte-reversal in masked `Nat`.
pub open(pub) ghost fn k_bswap_nat(w: W, x: Nat) -> (r: Nat)
    ensures r < w.modulus()
{
    bswap_rec(x % w.modulus(), w_byte_count(w), 0) % w.modulus()
}

/// Castagnoli SSE4.2 `crc32` value semantics folding `w` low bytes of `data` into 32-bit `crc`.
pub open(pub) ghost fn k_crc32c_nat(w: W, crc: Nat, data: Nat) -> (r: Nat)
    ensures r < W::W32.modulus()
{
    crc32_bytes_rec(
        X64_CRC32C_POLY,
        crc % W::W32.modulus(),
        data % w.modulus(),
        w_byte_count(w),
    ) % W::W32.modulus()
}

// ---- Stable `OpKey` Constants & `x64_sym_env` -------------------------------------------------------

/// Core `std::num::clz64` extension key (`0x0001`).
pub ghost const KEY_CORE_CLZ64: OpKey = OpKey(0x0001u64);
/// Core 32-bit `clz` extension key (`0x0002`).
pub ghost const KEY_CORE_CLZ32: OpKey = OpKey(0x0002u64);
/// Core 64-bit `ctz` extension key (`0x0005`).
pub ghost const KEY_CORE_CTZ64: OpKey = OpKey(0x0005u64);
/// Core 32-bit `ctz` extension key (`0x0006`).
pub ghost const KEY_CORE_CTZ32: OpKey = OpKey(0x0006u64);
/// Core `std::num::popcnt64` extension key (`0x0007`).
pub ghost const KEY_CORE_POPCNT64: OpKey = OpKey(0x0007u64);
/// Core 32-bit `popcnt` extension key (`0x0008`).
pub ghost const KEY_CORE_POPCNT32: OpKey = OpKey(0x0008u64);
/// Core 64-bit `bswap` extension key (`0x0009`).
pub ghost const KEY_CORE_BSWAP64: OpKey = OpKey(0x0009u64);
/// Core 32-bit `bswap` extension key (`0x000a`).
pub ghost const KEY_CORE_BSWAP32: OpKey = OpKey(0x000au64);
/// Core Castagnoli CRC-32C byte key (`0x0014`).
pub ghost const KEY_CORE_CRC32C_B: OpKey = OpKey(0x0014u64);
/// Core Castagnoli CRC-32C halfword key (`0x0015`).
pub ghost const KEY_CORE_CRC32C_H: OpKey = OpKey(0x0015u64);
/// Core Castagnoli CRC-32C word key (`0x0016`).
pub ghost const KEY_CORE_CRC32C_W: OpKey = OpKey(0x0016u64);
/// Core Castagnoli CRC-32C doubleword key (`0x0017`).
pub ghost const KEY_CORE_CRC32C_Q: OpKey = OpKey(0x0017u64);

/// Selected x86-64 64-bit `lzcnt` key.
pub ghost const KEY_X64_LZCNT64: OpKey = OpKey(0x8664_0001u64);
/// Selected x86-64 32-bit `lzcnt` key.
pub ghost const KEY_X64_LZCNT32: OpKey = OpKey(0x8664_0002u64);
/// Selected x86-64 64-bit `tzcnt` key.
pub ghost const KEY_X64_TZCNT64: OpKey = OpKey(0x8664_0005u64);
/// Selected x86-64 32-bit `tzcnt` key.
pub ghost const KEY_X64_TZCNT32: OpKey = OpKey(0x8664_0006u64);
/// Selected x86-64 64-bit `popcnt` key.
pub ghost const KEY_X64_POPCNT64: OpKey = OpKey(0x8664_0007u64);
/// Selected x86-64 32-bit `popcnt` key.
pub ghost const KEY_X64_POPCNT32: OpKey = OpKey(0x8664_0008u64);
/// Selected x86-64 64-bit `bswap` key.
pub ghost const KEY_X64_BSWAP64: OpKey = OpKey(0x8664_0009u64);
/// Selected x86-64 32-bit `bswap` key.
pub ghost const KEY_X64_BSWAP32: OpKey = OpKey(0x8664_000au64);
/// Selected x86-64 `crc32` byte key.
pub ghost const KEY_X64_CRC32C_B: OpKey = OpKey(0x8664_0014u64);
/// Selected x86-64 `crc32` word (16-bit) key.
pub ghost const KEY_X64_CRC32C_H: OpKey = OpKey(0x8664_0015u64);
/// Selected x86-64 `crc32` dword (32-bit) key.
pub ghost const KEY_X64_CRC32C_W: OpKey = OpKey(0x8664_0016u64);
/// Selected x86-64 `crc32` qword (64-bit) key.
pub ghost const KEY_X64_CRC32C_Q: OpKey = OpKey(0x8664_0017u64);
/// Selected x86-64 `lea` folded address-calculation key (`base + idx * scale + disp`).
pub ghost const KEY_X64_LEA_ADDR: OpKey = OpKey(0x8664_0050u64);

/// Evaluates an x86-64 or Core extension `OpKey` in masked `Nat`.
pub open(pub) ghost fn x64_ext_eval(k: OpKey, args: Seq<Nat>) -> Option<Nat> {
    if (k == KEY_CORE_CLZ64 || k == KEY_X64_LZCNT64) && args.len() == 1 {
        Option::Some(k_lzcnt_nat(W::W64, args.index_at(0)))
    } else if (k == KEY_CORE_CLZ32 || k == KEY_X64_LZCNT32) && args.len() == 1 {
        Option::Some(k_lzcnt_nat(W::W32, args.index_at(0)))
    } else if (k == KEY_CORE_CTZ64 || k == KEY_X64_TZCNT64) && args.len() == 1 {
        Option::Some(k_tzcnt_nat(W::W64, args.index_at(0)))
    } else if (k == KEY_CORE_CTZ32 || k == KEY_X64_TZCNT32) && args.len() == 1 {
        Option::Some(k_tzcnt_nat(W::W32, args.index_at(0)))
    } else if (k == KEY_CORE_POPCNT64 || k == KEY_X64_POPCNT64) && args.len() == 1 {
        Option::Some(k_popcnt_nat(W::W64, args.index_at(0)))
    } else if (k == KEY_CORE_POPCNT32 || k == KEY_X64_POPCNT32) && args.len() == 1 {
        Option::Some(k_popcnt_nat(W::W32, args.index_at(0)))
    } else if (k == KEY_CORE_BSWAP64 || k == KEY_X64_BSWAP64) && args.len() == 1 {
        Option::Some(k_bswap_nat(W::W64, args.index_at(0)))
    } else if (k == KEY_CORE_BSWAP32 || k == KEY_X64_BSWAP32) && args.len() == 1 {
        Option::Some(k_bswap_nat(W::W32, args.index_at(0)))
    } else if (k == KEY_CORE_CRC32C_B || k == KEY_X64_CRC32C_B) && args.len() == 2 {
        Option::Some(k_crc32c_nat(W::W8, args.index_at(0), args.index_at(1)))
    } else if (k == KEY_CORE_CRC32C_H || k == KEY_X64_CRC32C_H) && args.len() == 2 {
        Option::Some(k_crc32c_nat(W::W16, args.index_at(0), args.index_at(1)))
    } else if (k == KEY_CORE_CRC32C_W || k == KEY_X64_CRC32C_W) && args.len() == 2 {
        Option::Some(k_crc32c_nat(W::W32, args.index_at(0), args.index_at(1)))
    } else if (k == KEY_CORE_CRC32C_Q || k == KEY_X64_CRC32C_Q) && args.len() == 2 {
        Option::Some(k_crc32c_nat(W::W64, args.index_at(0), args.index_at(1)))
    } else if k == KEY_X64_LEA_ADDR && args.len() == 4 {
        let base = args.index_at(0) % W::W64.modulus();
        let idx = args.index_at(1) % W::W64.modulus();
        let sh = args.index_at(2) % 4;
        let disp = args.index_at(3) % W::W64.modulus();
        Option::Some(((base + idx * (2 as Nat).pow(sh) + disp) % W::W64.modulus()) as Nat)
    } else {
        Option::None
    }
}

/// Scalar sort signatures for x86-64 extension keys.
pub open(pub) ghost fn x64_ext_sorts(k: OpKey) -> Option<(Seq<ScalarSort>, ScalarSort)> {
    let w64 = ScalarSort::Word(W::W64);
    let w32 = ScalarSort::Word(W::W32);
    if k == KEY_CORE_CLZ64
        || k == KEY_X64_LZCNT64
        || k == KEY_CORE_CTZ64
        || k == KEY_X64_TZCNT64
        || k == KEY_CORE_POPCNT64
        || k == KEY_X64_POPCNT64
        || k == KEY_CORE_BSWAP64
        || k == KEY_X64_BSWAP64
    {
        Option::Some((Seq::singleton(w64), w64))
    } else if k == KEY_CORE_CLZ32
        || k == KEY_X64_LZCNT32
        || k == KEY_CORE_CTZ32
        || k == KEY_X64_TZCNT32
        || k == KEY_CORE_POPCNT32
        || k == KEY_X64_POPCNT32
        || k == KEY_CORE_BSWAP32
        || k == KEY_X64_BSWAP32
    {
        Option::Some((Seq::singleton(w32), w32))
    } else if k == KEY_CORE_CRC32C_B || k == KEY_X64_CRC32C_B {
        Option::Some((Seq::from([w32, ScalarSort::Word(W::W8)]), w32))
    } else if k == KEY_CORE_CRC32C_H || k == KEY_X64_CRC32C_H {
        Option::Some((Seq::from([w32, ScalarSort::Word(W::W16)]), w32))
    } else if k == KEY_CORE_CRC32C_W || k == KEY_X64_CRC32C_W {
        Option::Some((Seq::from([w32, w32]), w32))
    } else if k == KEY_CORE_CRC32C_Q || k == KEY_X64_CRC32C_Q {
        Option::Some((Seq::from([w32, w64]), w32))
    } else if k == KEY_X64_LEA_ADDR {
        Option::Some((Seq::from([w64, w64, ScalarSort::AnyWord, w64]), w64))
    } else {
        Option::None
    }
}

/// Canonical x86-64 symbolic environment for `pcb::sim::rule::sym_eval` and `rule_valid`.
pub open(pub) ghost fn x64_sym_env() -> SymEnv {
    SymEnv {
        ext: x64_ext_eval,
        ext_sorts: x64_ext_sorts,
        calc_fn: |_r: ExtRef, _args: Seq<Nat>| Option::None,
        side: |_r: ExtRef, _env: Radix<Nat>| -> Prop { true },
        check_side: |_r: ExtRef, _env: Radix<Nat>| true,
        check_side_sound: by crush,
    }
}

// ---- Checked `add`/`sub`/`imul` RFLAGS (`jo`/`jb`) & Guarded `cqo`/`idiv` Models --------------------

/// Sign bit (`0` or `1`) of a `w`-bit unsigned value `x`.
pub open(pub) ghost fn x64_sign_bit(w: W, x: Nat) -> (bit: Nat)
    ensures bit == 0 || bit == 1
{
    nat_shr(x % w.modulus(), (w.bits() - 1) as Nat) % 2
}

/// x86-64 `add` Carry flag `CF == 1` (`jb`/`jc` traps) iff unsigned `x%m + y%m >= m`.
pub open(pub) ghost fn x64_add_cf(w: W, x: Nat, y: Nat) -> (cf: bool)
    ensures cf <==> ((x % w.modulus()) + (y % w.modulus()) >= w.modulus())
{
    (x % w.modulus()) + (y % w.modulus()) >= w.modulus()
}

/// x86-64 `add` Overflow flag `OF == 1` (`jo` traps) iff signed addition overflows `w`.
pub open(pub) ghost fn x64_add_of(w: W, x: Nat, y: Nat) -> (of: bool)
    ensures true
{
    let sx = x64_sign_bit(w, x);
    let sy = x64_sign_bit(w, y);
    let sr = x64_sign_bit(w, (x % w.modulus()) + (y % w.modulus()));
    sx == sy && sr != sx
}

/// x86-64 `sub` Borrow/Carry flag `CF == 1` (`jb`/`jc` traps) iff unsigned `x%m < y%m`.
///
/// Unlike AArch64 (where `subs` sets `C == 0` on borrow and traps on `b.cc`), x86-64 sets
/// `CF == 1` on borrow so both unsigned `add` overflow and unsigned `sub` borrow trap via `jb`.
pub open(pub) ghost fn x64_sub_cf(w: W, x: Nat, y: Nat) -> (cf: bool)
    ensures cf <==> ((x % w.modulus()) < (y % w.modulus()))
{
    (x % w.modulus()) < (y % w.modulus())
}

/// x86-64 `sub` Overflow flag `OF == 1` (`jo` traps) iff signed subtraction overflows `w`.
pub open(pub) ghost fn x64_sub_of(w: W, x: Nat, y: Nat) -> (of: bool)
    ensures true
{
    let sx = x64_sign_bit(w, x);
    let sy = x64_sign_bit(w, y);
    let diff = ((x % w.modulus()) + w.modulus() - (y % w.modulus())) as Nat;
    let sr = x64_sign_bit(w, diff);
    sx != sy && sr != sx
}

/// Two's-complement signed `Int` reading of a `w`-bit unsigned value `x`.
pub open(pub) ghost fn x64_signed_int(w: W, x: Nat) -> (v: Int)
    ensures -(w.half() as Int) <= v && v < (w.half() as Int)
{
    let xm = x % w.modulus();
    if xm >= w.half() {
        (xm as Int) - (w.modulus() as Int)
    } else {
        xm as Int
    }
}

/// x86-64 `imul`/`mul` Overflow flag `OF == CF == 1` (`jo` traps) when the full product does not fit in `w`.
pub open(pub) ghost fn x64_mul_of(sg: Sg, w: W, x: Nat, y: Nat) -> (of: bool)
    ensures true
{
    match sg {
        Sg::U => ((x % w.modulus()) * (y % w.modulus())) >= w.modulus(),
        Sg::S => {
            let p = x64_signed_int(w, x) * x64_signed_int(w, y);
            p < -(w.half() as Int) || p >= (w.half() as Int)
        }
    }
}

/// Operational model of x86-64 `add` + `jb` (unsigned) / `jo` (signed) -> out-of-line `ud2`.
pub open(pub) ghost fn eval_x64_add_trap(
    sg: Sg,
    w: W,
    x: Nat,
    y: Nat,
    s: CoreTrace,
) -> Step<Val, CoreTrace> {
    let traps = match sg {
        Sg::U => x64_add_cf(w, x, y),
        Sg::S => x64_add_of(w, x, y),
    };
    if traps {
        Step::Trap(TrapKind::Overflow)
    } else {
        let sum = ((x % w.modulus()) + (y % w.modulus())) % w.modulus();
        Step::Next(Seq::singleton(Val::Word(w, sum)), s)
    }
}

/// Operational model of x86-64 `sub` + `jb` (unsigned) / `jo` (signed) -> out-of-line `ud2`.
pub open(pub) ghost fn eval_x64_sub_trap(
    sg: Sg,
    w: W,
    x: Nat,
    y: Nat,
    s: CoreTrace,
) -> Step<Val, CoreTrace> {
    let traps = match sg {
        Sg::U => x64_sub_cf(w, x, y),
        Sg::S => x64_sub_of(w, x, y),
    };
    if traps {
        Step::Trap(TrapKind::Overflow)
    } else {
        let diff = (((x % w.modulus()) + w.modulus() - (y % w.modulus())) as Nat) % w.modulus();
        Step::Next(Seq::singleton(Val::Word(w, diff)), s)
    }
}

/// Operational model of x86-64 `imul`/`mul` + `jo` -> out-of-line `ud2`.
pub open(pub) ghost fn eval_x64_imul_trap(
    sg: Sg,
    w: W,
    x: Nat,
    y: Nat,
    s: CoreTrace,
) -> Step<Val, CoreTrace> {
    if x64_mul_of(sg, w, x, y) {
        Step::Trap(TrapKind::Overflow)
    } else {
        let prod = ((x % w.modulus()) * (y % w.modulus())) % w.modulus();
        Step::Next(Seq::singleton(Val::Word(w, prod)), s)
    }
}

/// Operational model of x86-64 guarded `cqo`/`cdq` + `idiv` (signed) or zero-`rdx` + `div` (unsigned):
/// checks `divisor == 0` -> `TrapKind::DivZero` and signed `MIN / -1` -> `TrapKind::Overflow`
/// before executing hardware `idiv`/`div` (preventing unexcused `#DE` `Fault`).
pub open(pub) ghost fn eval_x64_cqo_idiv(
    sg: Sg,
    w: W,
    is_rem: bool,
    x: Nat,
    y: Nat,
    s: CoreTrace,
) -> Step<Val, CoreTrace> {
    let xm = x % w.modulus();
    let ym = y % w.modulus();
    if ym == 0 {
        Step::Trap(TrapKind::DivZero)
    } else {
        match sg {
            Sg::U => {
                let res = if is_rem { xm % ym } else { xm / ym };
                Step::Next(Seq::singleton(Val::Word(w, res)), s)
            }
            Sg::S => {
                if xm == w.half() && ym == w.max_val() {
                    Step::Trap(TrapKind::Overflow)
                } else {
                    let sx = x64_signed_int(w, xm);
                    let sy = x64_signed_int(w, ym);
                    let q_int = sx / sy;
                    let res_int = if is_rem { sx - q_int * sy } else { q_int };
                    let res_nat = res_int.rem_euclid(w.modulus() as Int) as Nat;
                    Step::Next(Seq::singleton(Val::Word(w, res_nat)), s)
                }
            }
        }
    }
}

// ---- `pcb::sim::rule::Rule` Constructors & Bundled x86-64 Rule Library ------------------------------

/// Helper building an unconditional `Rule` from `(lhs, rhs)`.
pub open(pub) ghost fn mk_rule(lhs: SymPat, rhs: SymPat) -> (r: Rule)
    ensures r.lhs == lhs && r.rhs == rhs && r.side == Option::None
{
    Rule {
        lhs,
        rhs,
        side: Option::None,
    }
}

/// Helper building a 1-argument `SymPat::Op`.
pub open(pub) ghost fn pat_op1(op: SymOp, a: SymPat) -> SymPat {
    SymPat::Op(op, SymPats::Cons(a, SymPats::Nil))
}

/// Helper building a 2-argument `SymPat::Op`.
pub open(pub) ghost fn pat_op2(op: SymOp, a: SymPat, b: SymPat) -> SymPat {
    SymPat::Op(op, SymPats::Cons(a, SymPats::Cons(b, SymPats::Nil)))
}

/// Commutativity of wrapping addition at width `w` (supports two-address `dst = dst + src` coalescing).
pub open(pub) ghost fn rule_x64_add_comm(w: W) -> Rule {
    mk_rule(
        pat_op2(SymOp::Word(Bin::Add, w), SymPat::Var(0), SymPat::Var(1)),
        pat_op2(SymOp::Word(Bin::Add, w), SymPat::Var(1), SymPat::Var(0)),
    )
}

/// Commutativity of wrapping multiplication at width `w` (supports two-address `imul` coalescing).
pub open(pub) ghost fn rule_x64_mul_comm(w: W) -> Rule {
    mk_rule(
        pat_op2(SymOp::Word(Bin::Mul, w), SymPat::Var(0), SymPat::Var(1)),
        pat_op2(SymOp::Word(Bin::Mul, w), SymPat::Var(1), SymPat::Var(0)),
    )
}

/// Self-XOR idiom `xor r, r` clears a register to zero (`x ^ x == 0`).
pub open(pub) ghost fn rule_x64_xor_self_zero(w: W) -> Rule {
    mk_rule(
        pat_op2(SymOp::Word(Bin::Xor, w), SymPat::Var(0), SymPat::Var(0)),
        SymPat::Lit(0),
    )
}

/// Self-subtraction cancels to zero (`x - x == 0`).
pub open(pub) ghost fn rule_x64_sub_self_zero(w: W) -> Rule {
    mk_rule(
        pat_op2(SymOp::Word(Bin::Sub, w), SymPat::Var(0), SymPat::Var(0)),
        SymPat::Lit(0),
    )
}

/// Power-of-two multiplication selects to `shl r, imm8` (`k < w.bits()`).
pub open(pub) ghost fn rule_x64_mul_pow2_shl(w: W, k: Nat) -> Rule {
    mk_rule(
        pat_op2(SymOp::Word(Bin::Mul, w), SymPat::Var(0), SymPat::Lit(2.pow(k))),
        pat_op2(SymOp::Word(Bin::Shl, w), SymPat::Var(0), SymPat::Lit(k)),
    )
}

/// Unsigned division by `2^k` selects to `shr r, imm8` instead of `div`.
pub open(pub) ghost fn rule_x64_udiv_pow2_shr(w: W, k: Nat) -> Rule {
    mk_rule(
        pat_op2(SymOp::WordSg(Bin::Div, Sg::U, w), SymPat::Var(0), SymPat::Lit(2.pow(k))),
        pat_op2(SymOp::WordSg(Bin::Shr, Sg::U, w), SymPat::Var(0), SymPat::Lit(k)),
    )
}

/// Unsigned remainder by `2^k` selects to `and r, (2^k - 1)` instead of `div`.
pub open(pub) ghost fn rule_x64_urem_pow2_and(w: W, k: Nat) -> Rule {
    mk_rule(
        pat_op2(SymOp::WordSg(Bin::Rem, Sg::U, w), SymPat::Var(0), SymPat::Lit(2.pow(k))),
        pat_op2(SymOp::Word(Bin::And, w), SymPat::Var(0), SymPat::Lit((2.pow(k) - 1) as Nat)),
    )
}

/// Folds `base + idx * 2^sh + disp` (`sh in 0..=3`) into a single 3-operand x86-64 `lea`.
pub open(pub) ghost fn rule_x64_lea_addr(sh: Nat) -> Rule {
    let scaled = pat_op2(SymOp::Word(Bin::Shl, W::W64), SymPat::Var(1), SymPat::Lit(sh));
    let sum = pat_op2(SymOp::Word(Bin::Add, W::W64), SymPat::Var(0), scaled);
    let lhs = pat_op2(SymOp::Word(Bin::Add, W::W64), sum, SymPat::Var(2));
    let rhs = SymPat::Op(
        SymOp::Ext(KEY_X64_LEA_ADDR),
        SymPats::Cons(
            SymPat::Var(0),
            SymPats::Cons(
                SymPat::Var(1),
                SymPats::Cons(SymPat::Lit(sh), SymPats::Cons(SymPat::Var(2), SymPats::Nil)),
            ),
        ),
    );
    mk_rule(lhs, rhs)
}

/// 64-bit `lzcnt` selection rule (`KEY_CORE_CLZ64 -> KEY_X64_LZCNT64`).
pub open(pub) ghost fn rule_x64_sel_lzcnt64() -> Rule {
    mk_rule(
        pat_op1(SymOp::Ext(KEY_CORE_CLZ64), SymPat::Var(0)),
        pat_op1(SymOp::Ext(KEY_X64_LZCNT64), SymPat::Var(0)),
    )
}

/// 64-bit `tzcnt` selection rule (`KEY_CORE_CTZ64 -> KEY_X64_TZCNT64`).
pub open(pub) ghost fn rule_x64_sel_tzcnt64() -> Rule {
    mk_rule(
        pat_op1(SymOp::Ext(KEY_CORE_CTZ64), SymPat::Var(0)),
        pat_op1(SymOp::Ext(KEY_X64_TZCNT64), SymPat::Var(0)),
    )
}

/// 64-bit `popcnt` selection rule (`KEY_CORE_POPCNT64 -> KEY_X64_POPCNT64`).
pub open(pub) ghost fn rule_x64_sel_popcnt64() -> Rule {
    mk_rule(
        pat_op1(SymOp::Ext(KEY_CORE_POPCNT64), SymPat::Var(0)),
        pat_op1(SymOp::Ext(KEY_X64_POPCNT64), SymPat::Var(0)),
    )
}

/// 64-bit `bswap` selection rule (`KEY_CORE_BSWAP64 -> KEY_X64_BSWAP64`).
pub open(pub) ghost fn rule_x64_sel_bswap64() -> Rule {
    mk_rule(
        pat_op1(SymOp::Ext(KEY_CORE_BSWAP64), SymPat::Var(0)),
        pat_op1(SymOp::Ext(KEY_X64_BSWAP64), SymPat::Var(0)),
    )
}

/// Castagnoli SSE4.2 `crc32` selection rule at width `w`.
pub open(pub) ghost fn rule_x64_sel_crc32c(w: W) -> Rule {
    let (k_core, k_x64) = match w {
        W::W8 => (KEY_CORE_CRC32C_B, KEY_X64_CRC32C_B),
        W::W16 => (KEY_CORE_CRC32C_H, KEY_X64_CRC32C_H),
        W::W32 => (KEY_CORE_CRC32C_W, KEY_X64_CRC32C_W),
        W::W64 => (KEY_CORE_CRC32C_Q, KEY_X64_CRC32C_Q),
    };
    mk_rule(
        pat_op2(SymOp::Ext(k_core), SymPat::Var(0), SymPat::Var(1)),
        pat_op2(SymOp::Ext(k_x64), SymPat::Var(0), SymPat::Var(1)),
    )
}

/// Canonical verified x86-64 instruction-selection & algebraic rewrite rule library.
pub open(pub) ghost fn x64_rule_library() -> Seq<Rule> {
    Seq::from([
        rule_x64_add_comm(W::W64),
        rule_x64_add_comm(W::W32),
        rule_x64_mul_comm(W::W64),
        rule_x64_mul_comm(W::W32),
        rule_x64_xor_self_zero(W::W64),
        rule_x64_xor_self_zero(W::W32),
        rule_x64_sub_self_zero(W::W64),
        rule_x64_lea_addr(0),
        rule_x64_lea_addr(1),
        rule_x64_lea_addr(2),
        rule_x64_lea_addr(3),
        rule_x64_sel_lzcnt64(),
        rule_x64_sel_tzcnt64(),
        rule_x64_sel_popcnt64(),
        rule_x64_sel_bswap64(),
        rule_x64_sel_crc32c(W::W64),
    ])
}

// ---- Surface `#[rule]` Selection Laws ---------------------------------------------------------------

/// Selects `std::num::clz64` (`clz64_def`) to x86-64 `lzcnt r64, r/m64` (`tcb::spec::isa::x64::conv::k_clz`).
#[rule]
pub law sel_lzcnt(x: u64)
    ensures clz64_def(x) == tcb_k_clz(x)
    by decide;

/// Selects 64-bit trailing-zero count to x86-64 `tzcnt r64, r/m64` (`tcb::spec::isa::x64::conv::k_ctz`).
#[rule]
pub law sel_tzcnt(x: u64)
    ensures (x.trailing_zeros() as u64) == tcb_k_ctz(x)
    by decide;

/// Selects `std::num::popcnt64` (`popcnt64_def`) to x86-64 `popcnt r64, r/m64` (`tcb::spec::isa::x64::conv::k_popcnt`).
#[rule]
pub law sel_popcnt(x: u64)
    ensures popcnt64_def(x) == tcb_k_popcnt(x)
    by decide;

/// Selects 64-bit byte-swap to x86-64 `bswap r64` (`tcb::spec::isa::x64::conv::k_bswap`).
#[rule]
pub law sel_bswap(x: u64)
    ensures x.swap_bytes() == tcb_k_bswap(x)
    by decide;

/// Selects `std::num::crc32c_u64` (`crc32c_u64_def`) to SSE4.2 `crc32 r64, r/m64` (`tcb::spec::isa::x64::conv::k_crc32c`).
#[rule]
pub law sel_crc32c_u64(crc: u32, data: u64)
    ensures crc32c_u64_def(crc, data) == tcb_k_crc32c(crc, data, Size::B64)
    by decide;

/// Commutes two-address wrapping addition `x + y == y + x` to eliminate an entry `mov` when `y` is dead.
#[rule]
pub law sel_two_addr_add64(x: u64, y: u64)
    ensures x.wrapping_add(y) == y.wrapping_add(x)
    by bv;

/// Commutes two-address wrapping multiplication `x * y == y * x` for 2-operand `imul`.
#[rule]
pub law sel_two_addr_mul64(x: u64, y: u64)
    ensures x.wrapping_mul(y) == y.wrapping_mul(x)
    by bv;

/// Folds 3-operand scaled address arithmetic `base + (idx << scale) + disp` (`scale <= 3`) into `lea`.
#[rule]
pub law sel_lea_scaled_add64(base: u64, idx: u64, scale: u32, disp: u64)
    requires scale <= 3u32
    ensures base.wrapping_add(idx << scale).wrapping_add(disp)
        == base.wrapping_add(idx.wrapping_mul(1u64 << scale)).wrapping_add(disp)
    by bv;

/// Selects 64-bit wrapping left shift with variable count masked by `63` (matching `shl r64, cl`).
#[rule]
pub law sel_shift_cl_shl64(x: u64, cnt: u32)
    ensures x.wrapping_shl(cnt) == (x << (cnt & 63u32))
    by bv;

/// Selects 64-bit wrapping unsigned right shift with variable count masked by `63` (matching `shr r64, cl`).
#[rule]
pub law sel_shift_cl_shr64(x: u64, cnt: u32)
    ensures x.wrapping_shr(cnt) == (x >> (cnt & 63u32))
    by bv;

/// Selects 64-bit wrapping multiplication by `2^k` (`k < 64`) into `shl r64, imm8`.
#[rule]
pub law sel_mul_pow2_shl64(x: u64, k: u32)
    requires k < 64u32
    ensures x.wrapping_mul(1u64 << k) == (x << k)
    by bv;

/// Selects 64-bit unsigned division by `2^k` (`k < 64`) into `shr r64, imm8` (avoiding `div`).
#[rule]
pub law sel_udiv_pow2_shr64(x: u64, k: u32)
    requires k < 64u32
    ensures (x / (1u64 << k)) == (x >> k)
    by bv;

/// Selects 64-bit unsigned remainder by `2^k` (`k < 64`) into `and r64, (2^k - 1)` (avoiding `div`).
#[rule]
pub law sel_urem_pow2_and64(x: u64, k: u32)
    requires k < 64u32
    ensures (x % (1u64 << k)) == (x & ((1u64 << k).wrapping_sub(1u64)))
    by bv;

/// Fuses checked unsigned 64-bit addition into `add` + `jb` (`x64_add_cf`).
#[rule]
pub law sel_add64_chk_jb(x: u64, y: u64)
    ensures x64_add_cf(W::W64, x as Nat, y as Nat)
        <==> ((x as Nat) + (y as Nat) >= 18446744073709551616)
    by bv;

/// Fuses checked signed 64-bit addition into `add` + `jo` (`x64_add_of`).
#[rule]
pub law sel_add64_chk_jo(x: i64, y: i64)
    ensures x64_add_of(
        W::W64,
        x.cast_unsigned() as Nat,
        y.cast_unsigned() as Nat,
    ) <==> (((x as Int) + (y as Int) < (i64::MIN as Int))
        || ((x as Int) + (y as Int) > (i64::MAX as Int)))
    by bv;

/// Fuses checked unsigned 64-bit subtraction into `sub` + `jb` (`x64_sub_cf`).
#[rule]
pub law sel_sub64_chk_jb(x: u64, y: u64)
    ensures x64_sub_cf(W::W64, x as Nat, y as Nat) <==> (x < y)
    by bv;

/// Fuses checked signed 64-bit subtraction into `sub` + `jo` (`x64_sub_of`).
#[rule]
pub law sel_sub64_chk_jo(x: i64, y: i64)
    ensures x64_sub_of(
        W::W64,
        x.cast_unsigned() as Nat,
        y.cast_unsigned() as Nat,
    ) <==> (((x as Int) - (y as Int) < (i64::MIN as Int))
        || ((x as Int) - (y as Int) > (i64::MAX as Int)))
    by bv;

/// Guards signed 64-bit `cqo` + `idiv` against `y == 0` and `i64::MIN / -1` overflow.
#[rule]
pub law sel_cqo_idiv_s64(x: i64, y: i64)
    requires y != 0i64 && !(x == i64::MIN && y == -1i64)
    ensures ((x / y) as Int) == (x as Int) / (y as Int)
    by bv;

/// Selects 64-bit self-XOR `x ^ x` to zero (`xor eax, eax`).
#[rule]
pub law sel_xor_self_zero64(x: u64)
    ensures (x ^ x) == 0u64
    by bv;

// ---- Executable Rule Catalog Cited by `machine/x64/isel.tl` -----------------------------------------

/// Identifiers for the x86-64 instruction-selection rewrite rules in `rules.tl`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum X64RuleKind {
    /// `clz64` -> `lzcnt r64, r/m64` (`sel_lzcnt`).
    SelLzcnt,
    /// `trailing_zeros` -> `tzcnt r64, r/m64` (`sel_tzcnt`).
    SelTzcnt,
    /// `popcnt64` -> `popcnt r64, r/m64` (`sel_popcnt`).
    SelPopcnt,
    /// `swap_bytes` -> `bswap r64` (`sel_bswap`).
    SelBswap,
    /// `crc32c_u64` -> `crc32 r64, r/m64` (`sel_crc32c_u64`).
    SelCrc32cU64,
    /// Two-address addition commutativity (`sel_two_addr_add64`).
    SelTwoAddrAdd64,
    /// Two-address multiplication commutativity (`sel_two_addr_mul64`).
    SelTwoAddrMul64,
    /// 3-operand `lea` scaled-index address folding (`sel_lea_scaled_add64`).
    SelLeaScaledAdd64,
    /// Variable left shift in `rcx`/`cl` (`sel_shift_cl_shl64`).
    SelShiftClShl64,
    /// Variable right shift in `rcx`/`cl` (`sel_shift_cl_shr64`).
    SelShiftClShr64,
    /// Power-of-two multiply -> `shl` (`sel_mul_pow2_shl64`).
    SelMulPow2Shl64,
    /// Power-of-two unsigned div -> `shr` (`sel_udiv_pow2_shr64`).
    SelUdivPow2Shr64,
    /// Power-of-two unsigned rem -> `and` (`sel_urem_pow2_and64`).
    SelUremPow2And64,
    /// Checked unsigned add -> `add` + `jb` (`sel_add64_chk_jb`).
    SelAdd64ChkJb,
    /// Checked signed add -> `add` + `jo` (`sel_add64_chk_jo`).
    SelAdd64ChkJo,
    /// Checked unsigned sub -> `sub` + `jb` (`sel_sub64_chk_jb`).
    SelSub64ChkJb,
    /// Checked signed sub -> `sub` + `jo` (`sel_sub64_chk_jo`).
    SelSub64ChkJo,
    /// Guarded signed `cqo` + `idiv` (`sel_cqo_idiv_s64`).
    SelCqoIdivS64,
    /// Self-XOR zeroing idiom (`sel_xor_self_zero64`).
    SelXorSelfZero64,
}

/// Resolves an `X64RuleKind` to its verified `LawRef` for inline citation in `SimWitness::rule`.
pub fn x64_rule_law_ref(kind: X64RuleKind) -> (r: LawRef)
    ensures r == r
{
    match kind {
        X64RuleKind::SelLzcnt => law_ref(sel_lzcnt),
        X64RuleKind::SelTzcnt => law_ref(sel_tzcnt),
        X64RuleKind::SelPopcnt => law_ref(sel_popcnt),
        X64RuleKind::SelBswap => law_ref(sel_bswap),
        X64RuleKind::SelCrc32cU64 => law_ref(sel_crc32c_u64),
        X64RuleKind::SelTwoAddrAdd64 => law_ref(sel_two_addr_add64),
        X64RuleKind::SelTwoAddrMul64 => law_ref(sel_two_addr_mul64),
        X64RuleKind::SelLeaScaledAdd64 => law_ref(sel_lea_scaled_add64),
        X64RuleKind::SelShiftClShl64 => law_ref(sel_shift_cl_shl64),
        X64RuleKind::SelShiftClShr64 => law_ref(sel_shift_cl_shr64),
        X64RuleKind::SelMulPow2Shl64 => law_ref(sel_mul_pow2_shl64),
        X64RuleKind::SelUdivPow2Shr64 => law_ref(sel_udiv_pow2_shr64),
        X64RuleKind::SelUremPow2And64 => law_ref(sel_urem_pow2_and64),
        X64RuleKind::SelAdd64ChkJb => law_ref(sel_add64_chk_jb),
        X64RuleKind::SelAdd64ChkJo => law_ref(sel_add64_chk_jo),
        X64RuleKind::SelSub64ChkJb => law_ref(sel_sub64_chk_jb),
        X64RuleKind::SelSub64ChkJo => law_ref(sel_sub64_chk_jo),
        X64RuleKind::SelCqoIdivS64 => law_ref(sel_cqo_idiv_s64),
        X64RuleKind::SelXorSelfZero64 => law_ref(sel_xor_self_zero64),
    }
}

/// Entry pairing an `X64RuleKind` with its priority weight and resolved `LawRef`.
#[derive(Copy, Clone, Eq)]
pub struct X64RuleEntry {
    /// Selection rule kind.
    pub kind: X64RuleKind,
    /// Relative pattern priority (higher values match before simpler fallbacks).
    pub priority: u32,
    /// Resolved `#[rule]` theorem handle cited in `SimWitness`.
    pub rule_ref: LawRef,
}

/// Returns the default priority-ordered x86-64 selection rule table for `X64Isel`.
pub fn default_x64_rule_entries() -> (entries: Vec<X64RuleEntry>) with Alloc
    ensures entries.len() == 19usize
{
    let mut entries: Vec<X64RuleEntry> = Vec::with_capacity(19usize);
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelLzcnt,
        priority: 100u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelLzcnt),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelTzcnt,
        priority: 100u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelTzcnt),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelPopcnt,
        priority: 100u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelPopcnt),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelBswap,
        priority: 100u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelBswap),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelCrc32cU64,
        priority: 100u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelCrc32cU64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelLeaScaledAdd64,
        priority: 90u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelLeaScaledAdd64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelAdd64ChkJb,
        priority: 85u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelAdd64ChkJb),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelAdd64ChkJo,
        priority: 85u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelAdd64ChkJo),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelSub64ChkJb,
        priority: 85u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelSub64ChkJb),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelSub64ChkJo,
        priority: 85u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelSub64ChkJo),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelCqoIdivS64,
        priority: 85u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelCqoIdivS64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelShiftClShl64,
        priority: 80u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelShiftClShl64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelShiftClShr64,
        priority: 80u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelShiftClShr64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelXorSelfZero64,
        priority: 75u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelXorSelfZero64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelMulPow2Shl64,
        priority: 70u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelMulPow2Shl64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelUdivPow2Shr64,
        priority: 70u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelUdivPow2Shr64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelUremPow2And64,
        priority: 70u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelUremPow2And64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelTwoAddrAdd64,
        priority: 60u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelTwoAddrAdd64),
    });
    entries.push(X64RuleEntry {
        kind: X64RuleKind::SelTwoAddrMul64,
        priority: 60u32,
        rule_ref: x64_rule_law_ref(X64RuleKind::SelTwoAddrMul64),
    });
    entries
}
