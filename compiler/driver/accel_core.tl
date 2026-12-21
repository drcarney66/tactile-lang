//! Pure, self-contained, zero-`World`-I/O Tactile verified accelerator core
//! (`compiler/driver/accel_core.tl`, ).
//!
//! Contains all 9 paired native executable checkers (Domain A reflective tactics + Domain B
//! 4-stage Binary PCC & whole-image checkers), their `Nat`/`Seq` reference specifications,
//! 100% real Pass-2c `_safe_*` machine-safety proofs (`0 brks`), Pass-2b `.ensures` postconditions,
//! quantified CIC equivalence laws (`native == ref`), and 4-stage `Core0` Binary PCC certificates.

use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u8, u16, u32, u64, usize};
use lang::seq::Seq;

// =================================================================================================
// Shared Constants & Exact Overflow-Free Bitwise/Modular Primitives
// =================================================================================================

pub const LIA_MAX_VAL: u64 = 1_048_576u64;
pub const LIA_MAX_ROWS: usize = 65_536usize;
pub const LIA_MAX_VARS: usize = 65_536usize;
pub const LIA_ROW_PROD_BOUND: u64 = 1_099_511_627_776u64; // 2^40 = LIA_MAX_VAL * LIA_MAX_VAL

pub const BV_W8: u32 = 8u32;
pub const BV_W16: u32 = 16u32;
pub const BV_W32: u32 = 32u32;
pub const BV_W64: u32 = 64u32;

pub const BV_OP_NOT: u32 = 0u32;
pub const BV_OP_NEG: u32 = 1u32;
pub const BV_OP_ADD: u32 = 2u32;
pub const BV_OP_SUB: u32 = 3u32;
pub const BV_OP_MUL: u32 = 4u32;
pub const BV_OP_AND: u32 = 5u32;
pub const BV_OP_OR: u32 = 6u32;
pub const BV_OP_XOR: u32 = 7u32;
pub const BV_OP_SHL: u32 = 8u32;
pub const BV_OP_LSHR: u32 = 9u32;
pub const BV_OP_EQ: u32 = 10u32;
pub const BV_OP_ULE: u32 = 11u32;
pub const BV_OP_ULT: u32 = 12u32;

pub const RING_MAX_COEFF: u64 = 4_611_686_018_427_387_903u64; // 2^62 - 1

pub const CC_REFL: u32 = 0u32;
pub const CC_HYP: u32 = 1u32;
pub const CC_SYM: u32 = 2u32;
pub const CC_TRANS: u32 = 3u32;
pub const CC_CONG1: u32 = 4u32;
pub const CC_CONG2: u32 = 5u32;
pub const CC_CONG3: u32 = 6u32;

// ---- Exact 1/8/16/32/64-bit bitwise operations (pure arithmetic, 100% CIC-provable) -------------

pub open(pub) ghost fn bv_bit_comb_ref(op: Nat, ba: Nat, bb: Nat) -> (r: Nat)
    ensures r <= 1
{
    if op == 5 {
        if ba == 1 { if bb == 1 { 1 } else { 0 } } else { 0 }
    } else if op == 6 {
        if ba == 1 { 1 } else if bb == 1 { 1 } else { 0 }
    } else {
        if ba == bb { 0 } else { 1 }
    }
}

pub fn bv_bit_comb_native(op: u32, ba: u64, bb: u64) -> (r: u64)
    ensures (r as Nat) == bv_bit_comb_ref(op as Nat, ba as Nat, bb as Nat)
    ensures r <= 1u64
{
    let res: u64 = if op == 5u32 {
        if ba == 1u64 { if bb == 1u64 { 1u64 } else { 0u64 } } else { 0u64 }
    } else if op == 6u32 {
        if ba == 1u64 { 1u64 } else if bb == 1u64 { 1u64 } else { 0u64 }
    } else {
        if ba == bb { 0u64 } else { 1u64 }
    };
    res
}

pub open(pub) ghost fn bv_bitwise8_ref(op: Nat, a: Nat, b: Nat) -> Nat {
    let b0 = bv_bit_comb_ref(op, a & 1, b & 1);
    let b1 = bv_bit_comb_ref(op, (a >> 1) & 1, (b >> 1) & 1);
    let b2 = bv_bit_comb_ref(op, (a >> 2) & 1, (b >> 2) & 1);
    let b3 = bv_bit_comb_ref(op, (a >> 3) & 1, (b >> 3) & 1);
    let b4 = bv_bit_comb_ref(op, (a >> 4) & 1, (b >> 4) & 1);
    let b5 = bv_bit_comb_ref(op, (a >> 5) & 1, (b >> 5) & 1);
    let b6 = bv_bit_comb_ref(op, (a >> 6) & 1, (b >> 6) & 1);
    let b7 = bv_bit_comb_ref(op, (a >> 7) & 1, (b >> 7) & 1);
    b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32 + b6 * 64 + b7 * 128
}

pub fn bv_bitwise8_native(op: u32, a: u64, b: u64) -> (r: u64)
    ensures (r as Nat) == bv_bitwise8_ref(op as Nat, a as Nat, b as Nat)
    ensures r <= 255u64
{
    let b0 = bv_bit_comb_native(op, a & 1u64, b & 1u64);
    let b1 = bv_bit_comb_native(op, (a >> 1u32) & 1u64, (b >> 1u32) & 1u64);
    let b2 = bv_bit_comb_native(op, (a >> 2u32) & 1u64, (b >> 2u32) & 1u64);
    let b3 = bv_bit_comb_native(op, (a >> 3u32) & 1u64, (b >> 3u32) & 1u64);
    let b4 = bv_bit_comb_native(op, (a >> 4u32) & 1u64, (b >> 4u32) & 1u64);
    let b5 = bv_bit_comb_native(op, (a >> 5u32) & 1u64, (b >> 5u32) & 1u64);
    let b6 = bv_bit_comb_native(op, (a >> 6u32) & 1u64, (b >> 6u32) & 1u64);
    let b7 = bv_bit_comb_native(op, (a >> 7u32) & 1u64, (b >> 7u32) & 1u64);
    b0 + b1 * 2u64 + b2 * 4u64 + b3 * 8u64 + b4 * 16u64 + b5 * 32u64 + b6 * 64u64 + b7 * 128u64
}

pub open(pub) ghost fn bv_bitwise16_ref(op: Nat, a: Nat, b: Nat) -> Nat {
    bv_bitwise8_ref(op, a, b) + bv_bitwise8_ref(op, a >> 8, b >> 8) * 256
}

pub fn bv_bitwise16_native(op: u32, a: u64, b: u64) -> (r: u64)
    ensures (r as Nat) == bv_bitwise16_ref(op as Nat, a as Nat, b as Nat)
    ensures r <= 65535u64
{
    let lo = bv_bitwise8_native(op, a, b);
    let hi = bv_bitwise8_native(op, a >> 8u32, b >> 8u32);
    lo + hi * 256u64
}

pub open(pub) ghost fn bv_bitwise32_ref(op: Nat, a: Nat, b: Nat) -> Nat {
    bv_bitwise16_ref(op, a, b) + bv_bitwise16_ref(op, a >> 16, b >> 16) * 65536
}

pub fn bv_bitwise32_native(op: u32, a: u64, b: u64) -> (r: u64)
    ensures (r as Nat) == bv_bitwise32_ref(op as Nat, a as Nat, b as Nat)
    ensures r <= 4_294_967_295u64
{
    let lo = bv_bitwise16_native(op, a, b);
    let hi = bv_bitwise16_native(op, a >> 16u32, b >> 16u32);
    lo + hi * 65536u64
}

pub open(pub) ghost fn bv_bitwise64_ref(op: Nat, a: Nat, b: Nat) -> Nat {
    bv_bitwise32_ref(op, a, b) + bv_bitwise32_ref(op, a >> 32, b >> 32) * 4_294_967_296
}

pub fn bv_bitwise64_native(op: u32, a: u64, b: u64) -> (r: u64)
    ensures (r as Nat) == bv_bitwise64_ref(op as Nat, a as Nat, b as Nat)
{
    let lo = bv_bitwise32_native(op, a, b);
    let hi = bv_bitwise32_native(op, a >> 32u32, b >> 32u32);
    lo + hi * 4_294_967_296u64
}

// =================================================================================================
// DOMAIN A — REFLECTIVE TACTIC CHECKERS (Pairings 1-4)
// =================================================================================================

// ---- Pairing 1: LIA Farkas Certificate Checker --------------------------------------------------

pub open(pub) ghost fn lia_mults_valid_prefix(mults: Seq<u64>, mult_is_neg: Seq<u64>, n: Nat) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        lia_mults_valid_prefix(mults, mult_is_neg, n - 1)
            && (mult_is_neg.index_at(n - 1) == 0u64)
            && ((mults.index_at(n - 1) as Nat) <= 1_048_576)
    }
}

pub open(pub) ghost fn lia_mults_valid_ref(mults: Seq<u64>, mult_is_neg: Seq<u64>) -> bool {
    if mults.len() != mult_is_neg.len() {
        false
    } else if mults.len() > 65_536 {
        false
    } else {
        lia_mults_valid_prefix(mults, mult_is_neg, mults.len())
    }
}

pub fn lia_mults_valid_native(mults: &[u64], mult_is_neg: &[u64]) -> (r: bool)
    ensures r == lia_mults_valid_ref(mults.view(), mult_is_neg.view())
{
    let n = mults.len();
    if n != mult_is_neg.len() {
        return false;
    }
    if n > 65_536usize {
        return false;
    }
    let mut i: usize = 0usize;
    let mut ok: bool = true;
    while i < n
        invariant (i as Nat) <= mults.view().len()
        invariant ok == lia_mults_valid_prefix(mults.view(), mult_is_neg.view(), i as Nat)
        decreases n - i
    {
        ok = ok && (mult_is_neg[i] == 0u64) && (mults[i] <= 1_048_576u64);
        i += 1usize;
    }
    ok
}

pub open(pub) ghost fn lia_prod_bounded_ref(m: Nat, c: Nat) -> (r: Nat)
    ensures r <= 1_099_511_627_776
{
    if m <= 1_048_576 {
        if c <= 1_048_576 { m * c } else { 0 }
    } else {
        0
    }
}

pub fn lia_prod_bounded_native(m: u64, c: u64) -> (r: u64)
    ensures (r as Nat) == lia_prod_bounded_ref(m as Nat, c as Nat)
    ensures r <= 1_099_511_627_776u64
{
    let res: u64 = if m <= 1_048_576u64 {
        if c <= 1_048_576u64 { m * c } else { 0u64 }
    } else {
        0u64
    };
    res
}

pub open(pub) ghost fn lia_var_sum_ref(
    num_vars: Nat, v: Nat, mults: Seq<u64>, coeffs: Seq<u64>, r: Nat,
) -> Nat
    decreases r
{
    if r == 0 {
        0
    } else {
        let idx = (r - 1) * num_vars + v;
        let c = if idx < coeffs.len() { coeffs.index_at(idx) as Nat } else { 0 };
        lia_var_sum_ref(num_vars, v, mults, coeffs, r - 1)
            + lia_prod_bounded_ref(mults.index_at(r - 1) as Nat, c)
    }
}

pub fn lia_var_sum_native(
    num_rows: usize,
    num_vars: usize,
    v: usize,
    mults: &[u64],
    coeffs: &[u64],
) -> (r: u64)
    requires num_rows <= 65_536usize && num_vars <= 65_536usize && v < num_vars
    requires mults.len() == num_rows && coeffs.len() == num_rows * num_vars
    ensures (r as Nat) == lia_var_sum_ref(num_vars as Nat, v as Nat, mults.view(), coeffs.view(), num_rows as Nat)
{
    let mut r_idx: usize = 0usize;
    let mut sum: u64 = 0u64;
    let mut cap: u64 = 0u64;
    while r_idx < num_rows
        invariant (r_idx as Nat) <= (num_rows as Nat)
        invariant (cap as Nat) == 1_099_511_627_776 * (r_idx as Nat)
        invariant sum <= cap
        invariant (sum as Nat) == lia_var_sum_ref(num_vars as Nat, v as Nat, mults.view(), coeffs.view(), r_idx as Nat)
        decreases num_rows - r_idx
    {
        let idx = r_idx * num_vars + v;
        let c = if idx < coeffs.len() { coeffs[idx] } else { 0u64 };
        let add_v = lia_prod_bounded_native(mults[r_idx], c);
        sum = sum + add_v;
        cap = cap + 1_099_511_627_776u64;
        r_idx += 1usize;
    }
    sum
}

pub open(pub) ghost fn lia_var_bounds_ref(
    num_vars: Nat, v: Nat, mults: Seq<u64>, pos_coeffs: Seq<u64>, neg_coeffs: Seq<u64>, r: Nat,
) -> bool
    decreases r
{
    if r == 0 {
        true
    } else {
        let m = mults.index_at(r - 1) as Nat;
        let idx = (r - 1) * num_vars + v;
        let step_ok = if idx < pos_coeffs.len() && idx < neg_coeffs.len() {
            m <= 1_048_576
                && (pos_coeffs.index_at(idx) as Nat) <= 1_048_576
                && (neg_coeffs.index_at(idx) as Nat) <= 1_048_576
        } else {
            false
        };
        lia_var_bounds_ref(num_vars, v, mults, pos_coeffs, neg_coeffs, r - 1) && step_ok
    }
}

pub fn lia_var_bounds_native(
    num_rows: usize,
    num_vars: usize,
    v: usize,
    mults: &[u64],
    pos_coeffs: &[u64],
    neg_coeffs: &[u64],
) -> (r: bool)
    requires num_rows <= 65_536usize && num_vars <= 65_536usize && v < num_vars
    requires mults.len() == num_rows
    requires pos_coeffs.len() == num_rows * num_vars && neg_coeffs.len() == num_rows * num_vars
    ensures r == lia_var_bounds_ref(num_vars as Nat, v as Nat, mults.view(), pos_coeffs.view(), neg_coeffs.view(), num_rows as Nat)
{
    let mut r_idx: usize = 0usize;
    let mut ok: bool = true;
    while r_idx < num_rows
        invariant (r_idx as Nat) <= (num_rows as Nat)
        invariant ok == lia_var_bounds_ref(num_vars as Nat, v as Nat, mults.view(), pos_coeffs.view(), neg_coeffs.view(), r_idx as Nat)
        decreases num_rows - r_idx
    {
        let idx = r_idx * num_vars + v;
        let step_ok = if idx < pos_coeffs.len() && idx < neg_coeffs.len() {
            mults[r_idx] <= 1_048_576u64 && pos_coeffs[idx] <= 1_048_576u64 && neg_coeffs[idx] <= 1_048_576u64
        } else {
            false
        };
        ok = ok && step_ok;
        r_idx += 1usize;
    }
    ok
}

pub open(pub) ghost fn lia_var_cancels_ref(
    num_rows: Nat, num_vars: Nat, v: Nat, mults: Seq<u64>, pos_coeffs: Seq<u64>, neg_coeffs: Seq<u64>,
) -> bool {
    if ((num_rows <= 65_536 && num_vars <= 65_536) && (v < num_vars && mults.len() == num_rows))
        && (pos_coeffs.len() == num_rows * num_vars && neg_coeffs.len() == num_rows * num_vars)
    {
        lia_var_bounds_ref(num_vars, v, mults, pos_coeffs, neg_coeffs, num_rows)
            && lia_var_sum_ref(num_vars, v, mults, pos_coeffs, num_rows)
                == lia_var_sum_ref(num_vars, v, mults, neg_coeffs, num_rows)
    } else { false }
}

pub fn lia_var_cancels_native(
    num_rows: usize,
    num_vars: usize,
    v: usize,
    mults: &[u64],
    pos_coeffs: &[u64],
    neg_coeffs: &[u64],
) -> (r: bool)
    ensures r == lia_var_cancels_ref(
        num_rows as Nat, num_vars as Nat, v as Nat,
        mults.view(), pos_coeffs.view(), neg_coeffs.view(),
    )
{
    if ((num_rows <= 65_536usize && num_vars <= 65_536usize) && (v < num_vars && mults.len() == num_rows))
        && (pos_coeffs.len() == num_rows * num_vars && neg_coeffs.len() == num_rows * num_vars)
    {
        let b_ok = lia_var_bounds_native(num_rows, num_vars, v, mults, pos_coeffs, neg_coeffs);
        let ps = lia_var_sum_native(num_rows, num_vars, v, mults, pos_coeffs);
        let ns = lia_var_sum_native(num_rows, num_vars, v, mults, neg_coeffs);
        b_ok && ps == ns
    } else { false }
}

pub open(pub) ghost fn lia_bias_sum_ref(mults: Seq<u64>, bias: Seq<u64>, r: Nat) -> Nat
    decreases r
{
    if r == 0 {
        0
    } else {
        lia_bias_sum_ref(mults, bias, r - 1)
            + lia_prod_bounded_ref(mults.index_at(r - 1) as Nat, bias.index_at(r - 1) as Nat)
    }
}

pub fn lia_bias_sum_native(mults: &[u64], bias: &[u64]) -> (r: u64)
    requires mults.len() <= 65_536usize && bias.len() == mults.len()
    ensures (r as Nat) == lia_bias_sum_ref(mults.view(), bias.view(), mults.view().len())
{
    let n = mults.len();
    let mut r_idx: usize = 0usize;
    let mut sum: u64 = 0u64;
    let mut cap: u64 = 0u64;
    while r_idx < n
        invariant (r_idx as Nat) <= mults.view().len()
        invariant (cap as Nat) == 1_099_511_627_776 * (r_idx as Nat)
        invariant sum <= cap
        invariant (sum as Nat) == lia_bias_sum_ref(mults.view(), bias.view(), r_idx as Nat)
        decreases n - r_idx
    {
        let add_v = lia_prod_bounded_native(mults[r_idx], bias[r_idx]);
        sum = sum + add_v;
        cap = cap + 1_099_511_627_776u64;
        r_idx += 1usize;
    }
    sum
}

pub open(pub) ghost fn lia_bias_bounds_ref(
    mults: Seq<u64>, pos_bias: Seq<u64>, neg_bias: Seq<u64>, r: Nat,
) -> bool
    decreases r
{
    if r == 0 {
        true
    } else {
        let m = mults.index_at(r - 1) as Nat;
        let pb = pos_bias.index_at(r - 1) as Nat;
        let nb = neg_bias.index_at(r - 1) as Nat;
        lia_bias_bounds_ref(mults, pos_bias, neg_bias, r - 1)
            && (m <= 1_048_576 && pb <= 1_048_576 && nb <= 1_048_576)
    }
}

pub fn lia_bias_bounds_native(mults: &[u64], pos_bias: &[u64], neg_bias: &[u64]) -> (r: bool)
    requires pos_bias.len() == mults.len() && neg_bias.len() == mults.len()
    ensures r == lia_bias_bounds_ref(mults.view(), pos_bias.view(), neg_bias.view(), mults.view().len())
{
    let n = mults.len();
    let mut r_idx: usize = 0usize;
    let mut ok: bool = true;
    while r_idx < n
        invariant (r_idx as Nat) <= mults.view().len()
        invariant ok == lia_bias_bounds_ref(mults.view(), pos_bias.view(), neg_bias.view(), r_idx as Nat)
        decreases n - r_idx
    {
        ok = ok && (mults[r_idx] <= 1_048_576u64 && pos_bias[r_idx] <= 1_048_576u64 && neg_bias[r_idx] <= 1_048_576u64);
        r_idx += 1usize;
    }
    ok
}

pub open(pub) ghost fn lia_bias_strict_pos_ref(
    mults: Seq<u64>, pos_bias: Seq<u64>, neg_bias: Seq<u64>,
) -> bool {
    if mults.len() <= 65_536 && pos_bias.len() == mults.len() && neg_bias.len() == mults.len() {
        lia_bias_bounds_ref(mults, pos_bias, neg_bias, mults.len())
            && lia_bias_sum_ref(mults, pos_bias, mults.len())
                > lia_bias_sum_ref(mults, neg_bias, mults.len())
    } else { false }
}

pub fn lia_bias_strict_pos_native(mults: &[u64], pos_bias: &[u64], neg_bias: &[u64]) -> (r: bool)
    ensures r == lia_bias_strict_pos_ref(mults.view(), pos_bias.view(), neg_bias.view())
{
    if mults.len() <= 65_536usize && pos_bias.len() == mults.len() && neg_bias.len() == mults.len() {
        let b_ok = lia_bias_bounds_native(mults, pos_bias, neg_bias);
        let ps = lia_bias_sum_native(mults, pos_bias);
        let ns = lia_bias_sum_native(mults, neg_bias);
        b_ok && ps > ns
    } else { false }
}

pub open(pub) ghost fn lia_all_vars_cancel_prefix(
    num_rows: Nat, num_vars: Nat, mults: Seq<u64>, pos_coeffs: Seq<u64>, neg_coeffs: Seq<u64>, k: Nat,
) -> bool
    decreases k
{
    if k == 0 {
        true
    } else {
        lia_all_vars_cancel_prefix(num_rows, num_vars, mults, pos_coeffs, neg_coeffs, k - 1)
            && lia_var_cancels_ref(num_rows, num_vars, k - 1, mults, pos_coeffs, neg_coeffs)
    }
}

pub fn lia_all_vars_cancel_native(
    num_rows: usize,
    num_vars: usize,
    mults: &[u64],
    pos_coeffs: &[u64],
    neg_coeffs: &[u64],
) -> (r: bool)
    ensures r == lia_all_vars_cancel_prefix(num_rows as Nat, num_vars as Nat, mults.view(), pos_coeffs.view(), neg_coeffs.view(), num_vars as Nat)
{
    let mut v: usize = 0usize;
    let mut vars_ok: bool = true;
    while v < num_vars
        invariant (v as Nat) <= (num_vars as Nat)
        invariant vars_ok == lia_all_vars_cancel_prefix(num_rows as Nat, num_vars as Nat, mults.view(), pos_coeffs.view(), neg_coeffs.view(), v as Nat)
        decreases num_vars - v
    {
        vars_ok = vars_ok && lia_var_cancels_native(num_rows, num_vars, v, mults, pos_coeffs, neg_coeffs);
        v += 1usize;
    }
    vars_ok
}

pub open(pub) ghost fn lia_farkas_check_ref(
    num_rows: Nat,
    num_vars: Nat,
    mults: Seq<u64>,
    mult_is_neg: Seq<u64>,
    pos_coeffs: Seq<u64>,
    neg_coeffs: Seq<u64>,
    pos_bias: Seq<u64>,
    neg_bias: Seq<u64>,
) -> bool {
    let dims_ok = if num_rows <= 65_536 && num_vars <= 65_536 {
        mults.len() == num_rows
            && pos_coeffs.len() == num_rows * num_vars
            && neg_coeffs.len() == num_rows * num_vars
    } else { false };
    let mb_ok = lia_mults_valid_ref(mults, mult_is_neg)
        && lia_bias_strict_pos_ref(mults, pos_bias, neg_bias);
    dims_ok
        && (mb_ok
            && lia_all_vars_cancel_prefix(num_rows, num_vars, mults, pos_coeffs, neg_coeffs, num_vars))
}

pub fn lia_farkas_dims_ok_native(
    num_rows: usize, num_vars: usize, mults: &[u64], pos_coeffs: &[u64], neg_coeffs: &[u64],
) -> (r: bool)
    ensures r == (if (num_rows as Nat) <= 65_536 && (num_vars as Nat) <= 65_536 {
        mults.view().len() == (num_rows as Nat)
            && pos_coeffs.view().len() == (num_rows as Nat) * (num_vars as Nat)
            && neg_coeffs.view().len() == (num_rows as Nat) * (num_vars as Nat)
    } else { false })
{
    if num_rows <= 65_536usize && num_vars <= 65_536usize {
        mults.len() == num_rows
            && pos_coeffs.len() == num_rows * num_vars
            && neg_coeffs.len() == num_rows * num_vars
    } else { false }
}

pub fn lia_farkas_check_native(
    num_rows: usize,
    num_vars: usize,
    mults: &[u64],
    mult_is_neg: &[u64],
    pos_coeffs: &[u64],
    neg_coeffs: &[u64],
    pos_bias: &[u64],
    neg_bias: &[u64],
) -> (r: bool)
    ensures r == lia_farkas_check_ref(
        num_rows as Nat, num_vars as Nat,
        mults.view(), mult_is_neg.view(),
        pos_coeffs.view(), neg_coeffs.view(),
        pos_bias.view(), neg_bias.view(),
    )
{
    let dims_ok = lia_farkas_dims_ok_native(num_rows, num_vars, mults, pos_coeffs, neg_coeffs);
    let mb_ok = lia_mults_valid_native(mults, mult_is_neg)
        && lia_bias_strict_pos_native(mults, pos_bias, neg_bias);
    dims_ok
        && (mb_ok
            && lia_all_vars_cancel_native(num_rows, num_vars, mults, pos_coeffs, neg_coeffs))
}

pub law lia_check_equiv(
    num_rows: usize,
    num_vars: usize,
    mults: &[u64],
    mult_is_neg: &[u64],
    pos_coeffs: &[u64],
    neg_coeffs: &[u64],
    pos_bias: &[u64],
    neg_bias: &[u64],
)
    ensures lia_farkas_check_native(
        num_rows, num_vars, mults, mult_is_neg, pos_coeffs, neg_coeffs, pos_bias, neg_bias,
    ) == lia_farkas_check_ref(
        num_rows as Nat, num_vars as Nat,
        mults.view(), mult_is_neg.view(),
        pos_coeffs.view(), neg_coeffs.view(),
        pos_bias.view(), neg_bias.view(),
    )
    by crush;

// ---- Pairing 2: Bitvector Evaluator & Truth-Table Row Checker -----------------------------------

pub open(pub) ghost fn bv_width_bits_ref(w: Nat) -> (r: Nat)
    ensures r >= 8 && r <= 64
{
    if w == 8 { 8 } else if w == 16 { 16 } else if w == 32 { 32 } else { 64 }
}

pub fn bv_width_bits_native(w: u32) -> (r: u32)
    ensures (r as Nat) == bv_width_bits_ref(w as Nat)
    ensures r >= 8u32 && r <= 64u32
{
    let res: u32 = if w == 8u32 { 8u32 } else if w == 16u32 { 16u32 } else if w == 32u32 { 32u32 } else { 64u32 };
    res
}

pub open(pub) ghost fn bv_mask_ref(w: Nat) -> Nat {
    if w == 8 {
        0xff
    } else if w == 16 {
        0xffff
    } else if w == 32 {
        0xffff_ffff
    } else {
        0xffff_ffff_ffff_ffff
    }
}

pub open(pub) ghost fn bv_trunc_ref(v: Nat, w: Nat) -> Nat {
    if w == 8 {
        v & 0xff
    } else if w == 16 {
        v & 0xffff
    } else if w == 32 {
        v & 0xffff_ffff
    } else {
        v
    }
}

pub fn bv_trunc_native(v: u64, w: u32) -> (r: u64)
    ensures (r as Nat) == bv_trunc_ref(v as Nat, w as Nat)
{
    let res: u64 = if w == 8u32 {
        v & 0xffu64
    } else if w == 16u32 {
        v & 0xffffu64
    } else if w == 32u32 {
        v & 0xffff_ffffu64
    } else {
        v
    };
    res
}

pub open(pub) ghost fn bv_add_mod64_ref(a: Nat, b: Nat) -> Nat {
    let al = a & 0xffff_ffff;
    let ah = (a >> 32) & 0xffff_ffff;
    let bl = b & 0xffff_ffff;
    let bh = (b >> 32) & 0xffff_ffff;
    let lo_sum = al + bl;
    let carry = (lo_sum >> 32) & 1;
    let hi_sum = (ah + bh + carry) & 0xffff_ffff;
    (hi_sum * 4_294_967_296) + (lo_sum & 0xffff_ffff)
}

pub fn bv_add_mod64_native(a: u64, b: u64) -> (r: u64)
    ensures (r as Nat) == bv_add_mod64_ref(a as Nat, b as Nat)
{
    let al = a & 0xffff_ffffu64;
    let ah = (a >> 32u32) & 0xffff_ffffu64;
    let bl = b & 0xffff_ffffu64;
    let bh = (b >> 32u32) & 0xffff_ffffu64;
    let lo_sum = al + bl;
    let carry = (lo_sum >> 32u32) & 1u64;
    let hi_sum = (ah + bh + carry) & 0xffff_ffffu64;
    hi_sum * 4_294_967_296u64 + (lo_sum & 0xffff_ffffu64)
}

/// 64-bit subtraction: `(a - b) mod 2^64` over two machine words.
pub open(pub) ghost fn bv_sub_mod64_ref(a: u64, b: u64) -> u64 {
    a.wrapping_sub(b)
}

pub fn bv_sub_mod64_native(a: u64, b: u64) -> (r: u64)
    ensures r == bv_sub_mod64_ref(a, b)
{
    a.wrapping_sub(b)
}

pub open(pub) ghost fn bv_mul_mod64_ref(a: Nat, b: Nat) -> Nat {
    let al = a & 0xffff_ffff;
    let ah = (a >> 32) & 0xffff_ffff;
    let bl = b & 0xffff_ffff;
    let bh = (b >> 32) & 0xffff_ffff;
    let p0 = al * bl;
    let p1 = (al * bh) & 0xffff_ffff;
    let p2 = (ah * bl) & 0xffff_ffff;
    let hi = (((p0 >> 32) & 0xffff_ffff) + p1 + p2) & 0xffff_ffff;
    (hi * 4_294_967_296) + (p0 & 0xffff_ffff)
}

pub fn bv_mul_mod64_native(a: u64, b: u64) -> (r: u64)
    ensures (r as Nat) == bv_mul_mod64_ref(a as Nat, b as Nat)
{
    let al = a & 0xffff_ffffu64;
    let ah = (a >> 32u32) & 0xffff_ffffu64;
    let bl = b & 0xffff_ffffu64;
    let bh = (b >> 32u32) & 0xffff_ffffu64;
    let p0 = al * bl;
    let p1 = (al * bh) & 0xffff_ffffu64;
    let p2 = (ah * bl) & 0xffff_ffffu64;
    let hi = (((p0 >> 32u32) & 0xffff_ffffu64) + p1 + p2) & 0xffff_ffffu64;
    hi * 4_294_967_296u64 + (p0 & 0xffff_ffffu64)
}

pub open(pub) ghost fn bv_shl_steps_ref(v: Nat, w: Nat, steps: Nat) -> Nat
    decreases steps
{
    if steps == 0 {
        bv_trunc_ref(v, w)
    } else {
        let prev = bv_shl_steps_ref(v, w, steps - 1);
        bv_trunc_ref(bv_add_mod64_ref(prev, prev), w)
    }
}

pub fn bv_shl_mod_native(a: u64, sh: u32, w: u32) -> (r: u64)
    ensures (r as Nat) == bv_shl_steps_ref(a as Nat, w as Nat, (sh as Nat) % bv_width_bits_ref(w as Nat))
{
    let bits = bv_width_bits_native(w);
    let steps = sh % bits;
    let mut acc = bv_trunc_native(a, w);
    let mut i: u32 = 0u32;
    while i < steps
        invariant (i as Nat) <= (steps as Nat)
        invariant (acc as Nat) == bv_shl_steps_ref(a as Nat, w as Nat, i as Nat)
        decreases steps - i
    {
        acc = bv_trunc_native(bv_add_mod64_native(acc, acc), w);
        i += 1u32;
    }
    acc
}

pub open(pub) ghost fn bv_lshr_mod_ref(va: Nat, sh: Nat, w: Nat) -> Nat {
    va >> (sh % bv_width_bits_ref(w))
}

pub fn bv_lshr_mod_native(va: u64, sh: u32, w: u32) -> (r: u64)
    ensures (r as Nat) == bv_lshr_mod_ref(va as Nat, sh as Nat, w as Nat)
{
    let bits = bv_width_bits_native(w);
    let eff = sh % bits;
    va >> eff
}

pub open(pub) ghost fn bv_eval_not_ref(va: Nat, m: Nat) -> Nat {
    if va <= m { m - va } else { 0 }
}

pub fn bv_eval_not_native(va: u64, m: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_not_ref(va as Nat, m as Nat)
{
    let res: u64 = if va <= m { m - va } else { 0u64 };
    res
}

pub open(pub) ghost fn bv_eval_neg_ref(va: Nat, m: Nat) -> Nat {
    if va == 0 { 0 } else if va <= m { (m - va) + 1 } else { 0 }
}

pub fn bv_eval_neg_native(va: u64, m: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_neg_ref(va as Nat, m as Nat)
{
    let res: u64 = if va == 0u64 { 0u64 } else if va <= m { (m - va) + 1u64 } else { 0u64 };
    res
}

pub open(pub) ghost fn bv_eval_notneg_ref(op: Nat, va: Nat, m: Nat) -> Nat {
    if op == 0 {
        bv_eval_not_ref(va, m)
    } else {
        bv_eval_neg_ref(va, m)
    }
}

pub fn bv_eval_notneg_native(op: u32, va: u64, m: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_notneg_ref(op as Nat, va as Nat, m as Nat)
{
    if op == 0u32 {
        bv_eval_not_native(va, m)
    } else {
        bv_eval_neg_native(va, m)
    }
}

pub open(pub) ghost fn bv_eval_submul_ref(op: Nat, va: u64, vb: u64) -> Nat {
    if op == 3 {
        bv_sub_mod64_ref(va, vb) as Nat
    } else {
        bv_mul_mod64_ref(va as Nat, vb as Nat)
    }
}

pub fn bv_eval_submul_native(op: u32, va: u64, vb: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_submul_ref(op as Nat, va, vb)
{
    if op == 3u32 {
        bv_sub_mod64_native(va, vb)
    } else {
        bv_mul_mod64_native(va, vb)
    }
}

pub open(pub) ghost fn bv_eval_addsubmul_ref(op: Nat, va: u64, vb: u64) -> Nat {
    if op == 2 {
        bv_add_mod64_ref(va as Nat, vb as Nat)
    } else {
        bv_eval_submul_ref(op, va, vb)
    }
}

pub fn bv_eval_addsubmul_native(op: u32, va: u64, vb: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_addsubmul_ref(op as Nat, va, vb)
{
    if op == 2u32 {
        bv_add_mod64_native(va, vb)
    } else {
        bv_eval_submul_native(op, va, vb)
    }
}

pub open(pub) ghost fn bv_eval_neg_rest_ref(op: Nat, va: u64, vb: u64, m: Nat) -> Nat {
    if op == 1 {
        bv_eval_neg_ref(va as Nat, m)
    } else {
        bv_eval_addsubmul_ref(op, va, vb)
    }
}

pub fn bv_eval_neg_rest_native(op: u32, va: u64, vb: u64, m: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_neg_rest_ref(op as Nat, va, vb, m as Nat)
{
    let res: u64 = if op == 1u32 {
        bv_eval_neg_native(va, m)
    } else {
        bv_eval_addsubmul_native(op, va, vb)
    };
    res
}

pub open(pub) ghost fn bv_eval_arith_ref(op: Nat, va: u64, vb: u64, m: Nat) -> Nat {
    if op == 0 {
        bv_eval_not_ref(va as Nat, m)
    } else {
        bv_eval_neg_rest_ref(op, va, vb, m)
    }
}

pub fn bv_eval_arith_native(op: u32, va: u64, vb: u64, m: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_arith_ref(op as Nat, va, vb, m as Nat)
{
    let res: u64 = if op == 0u32 {
        bv_eval_not_native(va, m)
    } else {
        bv_eval_neg_rest_native(op, va, vb, m)
    };
    res
}

pub open(pub) ghost fn bv_eval_shifts_ref(op: Nat, w: Nat, va: Nat, vb: Nat) -> Nat {
    if op == 8 {
        bv_shl_steps_ref(va, w, (vb & 0xffff_ffff) % bv_width_bits_ref(w))
    } else {
        bv_lshr_mod_ref(va, vb & 0xffff_ffff, w)
    }
}

pub fn bv_eval_shifts_native(op: u32, w: u32, va: u64, vb: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_shifts_ref(op as Nat, w as Nat, va as Nat, vb as Nat)
{
    let sh = u32::truncate(vb);
    let res: u64 = if op == 8u32 {
        bv_shl_mod_native(va, sh, w)
    } else {
        bv_lshr_mod_native(va, sh, w)
    };
    res
}

pub open(pub) ghost fn bv_eval_bits_ref(op: Nat, w: Nat, va: Nat, vb: Nat) -> Nat {
    if op == 8 || op == 9 {
        bv_eval_shifts_ref(op, w, va, vb)
    } else {
        bv_bitwise64_ref(op, va, vb)
    }
}

pub fn bv_eval_bits_native(op: u32, w: u32, va: u64, vb: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_bits_ref(op as Nat, w as Nat, va as Nat, vb as Nat)
{
    let res: u64 = if op == 8u32 || op == 9u32 {
        bv_eval_shifts_native(op, w, va, vb)
    } else {
        bv_bitwise64_native(op, va, vb)
    };
    res
}

pub open(pub) ghost fn bv_eval_cmp_ref(op: Nat, va: Nat, vb: Nat) -> Nat {
    if op == 10 {
        if va == vb { 1 } else { 0 }
    } else if op == 11 {
        if va <= vb { 1 } else { 0 }
    } else if op == 12 {
        if va < vb { 1 } else { 0 }
    } else {
        0
    }
}

pub fn bv_eval_cmp_native(op: u32, va: u64, vb: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_cmp_ref(op as Nat, va as Nat, vb as Nat)
{
    let res: u64 = if op == 10u32 {
        if va == vb { 1u64 } else { 0u64 }
    } else if op == 11u32 {
        if va <= vb { 1u64 } else { 0u64 }
    } else if op == 12u32 {
        if va < vb { 1u64 } else { 0u64 }
    } else {
        0u64
    };
    res
}

pub open(pub) ghost fn bv_eval_non_arith_ref(op: Nat, w: Nat, va: Nat, vb: Nat) -> Nat {
    if op < 10 {
        bv_eval_bits_ref(op, w, va, vb)
    } else {
        bv_eval_cmp_ref(op, va, vb)
    }
}

pub fn bv_eval_non_arith_native(op: u32, w: u32, va: u64, vb: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_non_arith_ref(op as Nat, w as Nat, va as Nat, vb as Nat)
{
    let res: u64 = if op < 10u32 {
        bv_eval_bits_native(op, w, va, vb)
    } else {
        bv_eval_cmp_native(op, va, vb)
    };
    res
}

pub open(pub) ghost fn bv_eval_raw_ref(op: Nat, w: Nat, va: u64, vb: u64, m: Nat) -> Nat {
    if op < 5 {
        bv_eval_arith_ref(op, va, vb, m)
    } else {
        bv_eval_non_arith_ref(op, w, va as Nat, vb as Nat)
    }
}

pub fn bv_eval_raw_native(op: u32, w: u32, va: u64, vb: u64, m: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_raw_ref(op as Nat, w as Nat, va, vb, m as Nat)
{
    let res: u64 = if op < 5u32 {
        bv_eval_arith_native(op, va, vb, m)
    } else {
        bv_eval_non_arith_native(op, w, va, vb)
    };
    res
}

pub open(pub) ghost fn bv_eval_op_ref(op: Nat, w: Nat, a: u64, b: u64) -> Nat {
    let va: u64 = if w == 8 { a & 0xff } else if w == 16 { a & 0xffff } else if w == 32 { a & 0xffff_ffff } else { a };
    let vb: u64 = if w == 8 { b & 0xff } else if w == 16 { b & 0xffff } else if w == 32 { b & 0xffff_ffff } else { b };
    let m = if w == 8 { 0xff } else if w == 16 { 0xffff } else if w == 32 { 0xffff_ffff } else { 0xffff_ffff_ffff_ffff };
    let raw = bv_eval_raw_ref(op, w, va, vb, m);
    if w == 8 { raw & 0xff } else if w == 16 { raw & 0xffff } else if w == 32 { raw & 0xffff_ffff } else { raw }
}

pub fn bv_eval_op_native(op: u32, w: u32, a: u64, b: u64) -> (r: u64)
    ensures (r as Nat) == bv_eval_op_ref(op as Nat, w as Nat, a, b)
{
    let va = if w == 8u32 { a & 0xffu64 } else if w == 16u32 { a & 0xffffu64 } else if w == 32u32 { a & 0xffff_ffffu64 } else { a };
    let vb = if w == 8u32 { b & 0xffu64 } else if w == 16u32 { b & 0xffffu64 } else if w == 32u32 { b & 0xffff_ffffu64 } else { b };
    let m = if w == 8u32 { 0xffu64 } else if w == 16u32 { 0xffffu64 } else if w == 32u32 { 0xffff_ffffu64 } else { 0xffff_ffff_ffff_ffffu64 };
    let raw = bv_eval_raw_native(op, w, va, vb, m);
    let res: u64 = if w == 8u32 { raw & 0xffu64 } else if w == 16u32 { raw & 0xffffu64 } else if w == 32u32 { raw & 0xffff_ffffu64 } else { raw };
    res
}

pub open(pub) ghost fn bv_check_rows_prefix(
    op: Nat, w: Nat, lhs_rows: Seq<u64>, rhs_rows: Seq<u64>, hyp_rows: Seq<u64>, exp_rows: Seq<u64>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let hyp_ok = hyp_rows.index_at(n - 1) != 0u64;
        let eval_v = bv_eval_op_ref(op, w, lhs_rows.index_at(n - 1), rhs_rows.index_at(n - 1));
        let row_ok = !hyp_ok || (eval_v == (exp_rows.index_at(n - 1) as Nat));
        bv_check_rows_prefix(op, w, lhs_rows, rhs_rows, hyp_rows, exp_rows, n - 1) && row_ok
    }
}

pub open(pub) ghost fn bv_check_rows_ref(
    op: Nat, w: Nat, lhs_rows: Seq<u64>, rhs_rows: Seq<u64>, hyp_rows: Seq<u64>, exp_rows: Seq<u64>,
) -> bool {
    if rhs_rows.len() == lhs_rows.len() && hyp_rows.len() == lhs_rows.len() && exp_rows.len() == lhs_rows.len() {
        bv_check_rows_prefix(op, w, lhs_rows, rhs_rows, hyp_rows, exp_rows, lhs_rows.len())
    } else { false }
}

pub fn bv_check_rows_native(
    op: u32, w: u32, lhs_rows: &[u64], rhs_rows: &[u64], hyp_rows: &[u64], exp_rows: &[u64],
) -> (r: bool)
    ensures r == bv_check_rows_ref(
        op as Nat, w as Nat, lhs_rows.view(), rhs_rows.view(), hyp_rows.view(), exp_rows.view(),
    )
{
    let n = lhs_rows.len();
    if rhs_rows.len() == n && hyp_rows.len() == n && exp_rows.len() == n {
        let mut i: usize = 0usize;
        let mut ok: bool = true;
        while i < n
            invariant (i as Nat) <= lhs_rows.view().len()
            invariant ok == bv_check_rows_prefix(op as Nat, w as Nat, lhs_rows.view(), rhs_rows.view(), hyp_rows.view(), exp_rows.view(), i as Nat)
            decreases n - i
        {
            let hyp_ok = hyp_rows[i] != 0u64;
            let eval_v = bv_eval_op_native(op, w, lhs_rows[i], rhs_rows[i]);
            let row_ok = !hyp_ok || (eval_v == exp_rows[i]);
            ok = ok && row_ok;
            i += 1usize;
        }
        ok
    } else { false }
}

pub open(pub) ghost fn bv_check_implication_prefix(hyp_ok: Seq<u64>, goal_val: Seq<u64>, n: Nat) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let row_ok = (hyp_ok.index_at(n - 1) == 0u64) || (goal_val.index_at(n - 1) != 0u64);
        bv_check_implication_prefix(hyp_ok, goal_val, n - 1) && row_ok
    }
}

pub open(pub) ghost fn bv_check_implication_rows_ref(hyp_ok: Seq<u64>, goal_val: Seq<u64>) -> bool {
    if goal_val.len() == hyp_ok.len() {
        bv_check_implication_prefix(hyp_ok, goal_val, hyp_ok.len())
    } else {
        false
    }
}

pub fn bv_check_implication_rows_native(hyp_ok: &[u64], goal_val: &[u64]) -> (r: bool)
    ensures r == bv_check_implication_rows_ref(hyp_ok.view(), goal_val.view())
{
    let n = hyp_ok.len();
    if goal_val.len() == n {
        let mut i: usize = 0usize;
        let mut ok: bool = true;
        while i < n
            invariant (i as Nat) <= hyp_ok.view().len()
            invariant ok == bv_check_implication_prefix(hyp_ok.view(), goal_val.view(), i as Nat)
            decreases n - i
        {
            let row_ok = (hyp_ok[i] == 0u64) || (goal_val[i] != 0u64);
            ok = ok && row_ok;
            i += 1usize;
        }
        ok
    } else {
        false
    }
}

pub law bv_check_equiv(
    op: u32, w: u32, lhs_rows: &[u64], rhs_rows: &[u64], hyp_rows: &[u64], exp_rows: &[u64],
)
    ensures bv_check_rows_native(op, w, lhs_rows, rhs_rows, hyp_rows, exp_rows)
        == bv_check_rows_ref(
            op as Nat, w as Nat, lhs_rows.view(), rhs_rows.view(), hyp_rows.view(), exp_rows.view(),
        )
        && bv_check_implication_rows_native(hyp_rows, exp_rows)
            == bv_check_implication_rows_ref(hyp_rows.view(), exp_rows.view())
    by crush;

// ---- Pairing 3: Ring Sparse Polynomial Zero & Equality Checker ----------------------------------

pub open(pub) ghost fn ring_sorted_prefix(keys: Seq<u64>, n: Nat) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let prev = n - 1;
        let step_ok = if prev == 0 { true } else { (keys.index_at(prev - 1) as Nat) < (keys.index_at(prev) as Nat) };
        ring_sorted_prefix(keys, prev) && step_ok
    }
}

pub fn ring_keys_sorted_native(keys: &[u64]) -> (r: bool)
    ensures r == ring_sorted_prefix(keys.view(), keys.view().len())
{
    let n = keys.len();
    let mut i: usize = 0usize;
    let mut ok: bool = true;
    while i < n
        invariant (i as Nat) <= keys.view().len()
        invariant ok == ring_sorted_prefix(keys.view(), i as Nat)
        decreases n - i
    {
        let step_ok = if i == 0usize { true } else { keys[i - 1usize] < keys[i] };
        ok = ok && step_ok;
        i += 1usize;
    }
    ok
}

pub open(pub) ghost fn ring_zero_terms_prefix(pos_c: Seq<u64>, neg_c: Seq<u64>, n: Nat) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        ring_zero_terms_prefix(pos_c, neg_c, n - 1) && (pos_c.index_at(n - 1) == neg_c.index_at(n - 1))
    }
}

pub open(pub) ghost fn ring_poly_is_zero_ref(keys: Seq<u64>, pos_c: Seq<u64>, neg_c: Seq<u64>) -> bool {
    if pos_c.len() == keys.len() && neg_c.len() == keys.len() {
        ring_sorted_prefix(keys, keys.len())
            && ring_zero_terms_prefix(pos_c, neg_c, keys.len())
    } else { false }
}

pub fn ring_poly_is_zero_native(keys: &[u64], pos_c: &[u64], neg_c: &[u64]) -> (r: bool)
    ensures r == ring_poly_is_zero_ref(keys.view(), pos_c.view(), neg_c.view())
{
    let n = keys.len();
    if pos_c.len() == n && neg_c.len() == n {
        let sorted_ok = ring_keys_sorted_native(keys);
        let mut i: usize = 0usize;
        let mut zero_ok: bool = true;
        while i < n
            invariant (i as Nat) <= keys.view().len()
            invariant zero_ok == ring_zero_terms_prefix(pos_c.view(), neg_c.view(), i as Nat)
            decreases n - i
        {
            zero_ok = zero_ok && (pos_c[i] == neg_c[i]);
            i += 1usize;
        }
        sorted_ok && zero_ok
    } else { false }
}

pub open(pub) ghost fn ring_eq_terms_prefix(
    ak: Seq<u64>, ap: Seq<u64>, an: Seq<u64>, bk: Seq<u64>, bp: Seq<u64>, bn: Seq<u64>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        let apv = ap.index_at(i) as Nat;
        let anv = an.index_at(i) as Nat;
        let bpv = bp.index_at(i) as Nat;
        let bnv = bn.index_at(i) as Nat;
        let coeff_eq = if apv <= 4_611_686_018_427_387_903
            && anv <= 4_611_686_018_427_387_903
            && bpv <= 4_611_686_018_427_387_903
            && bnv <= 4_611_686_018_427_387_903
        {
            (apv + bnv) == (bpv + anv)
        } else {
            false
        };
        let term_ok = ak.index_at(i) == bk.index_at(i) && coeff_eq;
        ring_eq_terms_prefix(ak, ap, an, bk, bp, bn, n - 1) && term_ok
    }
}

pub open(pub) ghost fn ring_poly_eq_ref(
    ak: Seq<u64>, ap: Seq<u64>, an: Seq<u64>, bk: Seq<u64>, bp: Seq<u64>, bn: Seq<u64>,
) -> bool {
    if ((ap.len() == ak.len() && an.len() == ak.len()) && (bk.len() == ak.len() && bp.len() == ak.len()))
        && bn.len() == ak.len()
    {
        ring_sorted_prefix(ak, ak.len())
            && ring_sorted_prefix(bk, bk.len())
            && ring_eq_terms_prefix(ak, ap, an, bk, bp, bn, ak.len())
    } else { false }
}

pub fn ring_poly_eq_native(
    ak: &[u64], ap: &[u64], an: &[u64], bk: &[u64], bp: &[u64], bn: &[u64],
) -> (r: bool)
    ensures r == ring_poly_eq_ref(ak.view(), ap.view(), an.view(), bk.view(), bp.view(), bn.view())
{
    let n = ak.len();
    if ((ap.len() == n && an.len() == n) && (bk.len() == n && bp.len() == n)) && bn.len() == n {
        let a_sorted = ring_keys_sorted_native(ak);
        let b_sorted = ring_keys_sorted_native(bk);
        let mut i: usize = 0usize;
        let mut eq_ok: bool = true;
        while i < n
            invariant (i as Nat) <= ak.view().len()
            invariant eq_ok == ring_eq_terms_prefix(ak.view(), ap.view(), an.view(), bk.view(), bp.view(), bn.view(), i as Nat)
            decreases n - i
        {
            let apv = ap[i];
            let anv = an[i];
            let bpv = bp[i];
            let bnv = bn[i];
            let coeff_eq = if apv <= 4_611_686_018_427_387_903u64
                && anv <= 4_611_686_018_427_387_903u64
                && bpv <= 4_611_686_018_427_387_903u64
                && bnv <= 4_611_686_018_427_387_903u64
            {
                (apv + bnv) == (bpv + anv)
            } else {
                false
            };
            let term_ok = ak[i] == bk[i] && coeff_eq;
            eq_ok = eq_ok && term_ok;
            i += 1usize;
        }
        a_sorted && b_sorted && eq_ok
    } else { false }
}

pub law ring_check_equiv(
    ak: &[u64], ap: &[u64], an: &[u64], bk: &[u64], bp: &[u64], bn: &[u64],
)
    ensures ring_poly_is_zero_native(ak, ap, an) == ring_poly_is_zero_ref(ak.view(), ap.view(), an.view())
        && ring_poly_eq_native(ak, ap, an, bk, bp, bn)
            == ring_poly_eq_ref(ak.view(), ap.view(), an.view(), bk.view(), bp.view(), bn.view())
    by crush;

// ---- Pairing 4: Congruence Closure DAG Proof-Step Verifier --------------------------------------

pub open(pub) ghost fn cc_step_ok_ref(
    node_fn: Seq<u32>,
    node_arg1: Seq<u32>,
    node_arg2: Seq<u32>,
    node_arg3: Seq<u32>,
    hyp_lhs: Seq<u32>,
    hyp_rhs: Seq<u32>,
    step_tag: Seq<u32>,
    step_lhs: Seq<u32>,
    step_rhs: Seq<u32>,
    step_p1: Seq<u32>,
    step_p2: Seq<u32>,
    step_p3: Seq<u32>,
    k: Nat,
) -> bool {
    let tag = step_tag.index_at(k) as Nat;
    let lhs = step_lhs.index_at(k) as Nat;
    let rhs = step_rhs.index_at(k) as Nat;
    let p1 = step_p1.index_at(k) as Nat;
    let p2 = step_p2.index_at(k) as Nat;
    let p3 = step_p3.index_at(k) as Nat;
    if tag == 0 {
        lhs == rhs && lhs < node_fn.len()
    } else if tag == 1 {
        if p1 < hyp_lhs.len() {
            lhs == (hyp_lhs.index_at(p1) as Nat)
                && rhs == (hyp_rhs.index_at(p1) as Nat)
        } else {
            false
        }
    } else if tag == 2 {
        if p1 < k {
            lhs == (step_rhs.index_at(p1) as Nat)
                && rhs == (step_lhs.index_at(p1) as Nat)
        } else {
            false
        }
    } else if tag == 3 {
        if p1 < k && p2 < k {
            step_rhs.index_at(p1) == step_lhs.index_at(p2)
                && lhs == (step_lhs.index_at(p1) as Nat)
                && rhs == (step_rhs.index_at(p2) as Nat)
        } else {
            false
        }
    } else if tag == 4 {
        if p1 < k && lhs < node_fn.len() && rhs < node_fn.len() {
            node_fn.index_at(lhs) == node_fn.index_at(rhs)
                && step_lhs.index_at(p1) == node_arg1.index_at(lhs)
                && step_rhs.index_at(p1) == node_arg1.index_at(rhs)
        } else {
            false
        }
    } else if tag == 5 {
        if p1 < k && p2 < k && lhs < node_fn.len() && rhs < node_fn.len() {
            node_fn.index_at(lhs) == node_fn.index_at(rhs)
                && step_lhs.index_at(p1) == node_arg1.index_at(lhs)
                && step_rhs.index_at(p1) == node_arg1.index_at(rhs)
                && step_lhs.index_at(p2) == node_arg2.index_at(lhs)
                && step_rhs.index_at(p2) == node_arg2.index_at(rhs)
        } else {
            false
        }
    } else if tag == 6 {
        if p1 < k && p2 < k && p3 < k && lhs < node_fn.len() && rhs < node_fn.len() {
            node_fn.index_at(lhs) == node_fn.index_at(rhs)
                && step_lhs.index_at(p1) == node_arg1.index_at(lhs)
                && step_rhs.index_at(p1) == node_arg1.index_at(rhs)
                && step_lhs.index_at(p2) == node_arg2.index_at(lhs)
                && step_rhs.index_at(p2) == node_arg2.index_at(rhs)
                && step_lhs.index_at(p3) == node_arg3.index_at(lhs)
                && step_rhs.index_at(p3) == node_arg3.index_at(rhs)
        } else {
            false
        }
    } else {
        false
    }
}

pub fn cc_verify_step_native(
    node_fn: &[u32],
    node_arg1: &[u32],
    node_arg2: &[u32],
    node_arg3: &[u32],
    hyp_lhs: &[u32],
    hyp_rhs: &[u32],
    step_tag: &[u32],
    step_lhs: &[u32],
    step_rhs: &[u32],
    step_p1: &[u32],
    step_p2: &[u32],
    step_p3: &[u32],
    k: usize,
) -> (r: bool)
    requires node_fn.len() == node_arg1.len() && node_fn.len() == node_arg2.len()
        && node_fn.len() == node_arg3.len()
    requires hyp_lhs.len() == hyp_rhs.len()
    requires step_tag.len() == step_lhs.len() && step_tag.len() == step_rhs.len()
        && step_tag.len() == step_p1.len() && step_tag.len() == step_p2.len()
        && step_tag.len() == step_p3.len()
    requires k < step_tag.len()
    ensures r == cc_step_ok_ref(
        node_fn.view(), node_arg1.view(), node_arg2.view(), node_arg3.view(),
        hyp_lhs.view(), hyp_rhs.view(),
        step_tag.view(), step_lhs.view(), step_rhs.view(), step_p1.view(), step_p2.view(), step_p3.view(),
        k as Nat,
    )
{
    let tag = step_tag[k];
    let lhs = step_lhs[k] as usize;
    let rhs = step_rhs[k] as usize;
    let p1 = step_p1[k] as usize;
    let p2 = step_p2[k] as usize;
    let p3 = step_p3[k] as usize;
    let res: bool = if tag == 0u32 {
        lhs == rhs && lhs < node_fn.len()
    } else if tag == 1u32 {
        if p1 < hyp_lhs.len() {
            lhs == (hyp_lhs[p1] as usize) && rhs == (hyp_rhs[p1] as usize)
        } else {
            false
        }
    } else if tag == 2u32 {
        if p1 < k {
            lhs == (step_rhs[p1] as usize) && rhs == (step_lhs[p1] as usize)
        } else {
            false
        }
    } else if tag == 3u32 {
        if p1 < k && p2 < k {
            step_rhs[p1] == step_lhs[p2]
                && lhs == (step_lhs[p1] as usize)
                && rhs == (step_rhs[p2] as usize)
        } else {
            false
        }
    } else if tag == 4u32 {
        if p1 < k && lhs < node_fn.len() && rhs < node_fn.len() {
            node_fn[lhs] == node_fn[rhs]
                && step_lhs[p1] == node_arg1[lhs]
                && step_rhs[p1] == node_arg1[rhs]
        } else {
            false
        }
    } else if tag == 5u32 {
        if p1 < k && p2 < k && lhs < node_fn.len() && rhs < node_fn.len() {
            node_fn[lhs] == node_fn[rhs]
                && step_lhs[p1] == node_arg1[lhs]
                && step_rhs[p1] == node_arg1[rhs]
                && step_lhs[p2] == node_arg2[lhs]
                && step_rhs[p2] == node_arg2[rhs]
        } else {
            false
        }
    } else if tag == 6u32 {
        if p1 < k && p2 < k && p3 < k && lhs < node_fn.len() && rhs < node_fn.len() {
            node_fn[lhs] == node_fn[rhs]
                && step_lhs[p1] == node_arg1[lhs]
                && step_rhs[p1] == node_arg1[rhs]
                && step_lhs[p2] == node_arg2[lhs]
                && step_rhs[p2] == node_arg2[rhs]
                && step_lhs[p3] == node_arg3[lhs]
                && step_rhs[p3] == node_arg3[rhs]
        } else {
            false
        }
    } else {
        false
    };
    res
}

pub open(pub) ghost fn cc_steps_prefix_ref(
    node_fn: Seq<u32>,
    node_arg1: Seq<u32>,
    node_arg2: Seq<u32>,
    node_arg3: Seq<u32>,
    hyp_lhs: Seq<u32>,
    hyp_rhs: Seq<u32>,
    step_tag: Seq<u32>,
    step_lhs: Seq<u32>,
    step_rhs: Seq<u32>,
    step_p1: Seq<u32>,
    step_p2: Seq<u32>,
    step_p3: Seq<u32>,
    n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        cc_steps_prefix_ref(
            node_fn, node_arg1, node_arg2, node_arg3, hyp_lhs, hyp_rhs,
            step_tag, step_lhs, step_rhs, step_p1, step_p2, step_p3, n - 1,
        ) && cc_step_ok_ref(
            node_fn, node_arg1, node_arg2, node_arg3, hyp_lhs, hyp_rhs,
            step_tag, step_lhs, step_rhs, step_p1, step_p2, step_p3, n - 1,
        )
    }
}

pub open(pub) ghost fn cc_verify_steps_ref(
    node_fn: Seq<u32>,
    node_arg1: Seq<u32>,
    node_arg2: Seq<u32>,
    node_arg3: Seq<u32>,
    hyp_lhs: Seq<u32>,
    hyp_rhs: Seq<u32>,
    step_tag: Seq<u32>,
    step_lhs: Seq<u32>,
    step_rhs: Seq<u32>,
    step_p1: Seq<u32>,
    step_p2: Seq<u32>,
    step_p3: Seq<u32>,
    root: Nat,
    goal_lhs: Nat,
    goal_rhs: Nat,
) -> bool {
    if ((node_fn.len() == node_arg1.len() && node_fn.len() == node_arg2.len() && node_fn.len() == node_arg3.len())
        && (hyp_lhs.len() == hyp_rhs.len() && step_tag.len() == step_lhs.len()))
        && ((step_tag.len() == step_rhs.len() && step_tag.len() == step_p1.len())
            && (step_tag.len() == step_p2.len() && step_tag.len() == step_p3.len() && root < step_tag.len()))
    {
        cc_steps_prefix_ref(
            node_fn, node_arg1, node_arg2, node_arg3, hyp_lhs, hyp_rhs,
            step_tag, step_lhs, step_rhs, step_p1, step_p2, step_p3, root + 1,
        )
            && (step_lhs.index_at(root) as Nat) == goal_lhs
            && (step_rhs.index_at(root) as Nat) == goal_rhs
    } else { false }
}

pub fn cc_verify_steps_native(
    node_fn: &[u32],
    node_arg1: &[u32],
    node_arg2: &[u32],
    node_arg3: &[u32],
    hyp_lhs: &[u32],
    hyp_rhs: &[u32],
    step_tag: &[u32],
    step_lhs: &[u32],
    step_rhs: &[u32],
    step_p1: &[u32],
    step_p2: &[u32],
    step_p3: &[u32],
    root: usize,
    goal_lhs: u32,
    goal_rhs: u32,
) -> (r: bool)
    ensures r == cc_verify_steps_ref(
        node_fn.view(), node_arg1.view(), node_arg2.view(), node_arg3.view(),
        hyp_lhs.view(), hyp_rhs.view(),
        step_tag.view(), step_lhs.view(), step_rhs.view(), step_p1.view(), step_p2.view(), step_p3.view(),
        root as Nat, goal_lhs as Nat, goal_rhs as Nat,
    )
{
    if ((node_fn.len() == node_arg1.len() && node_fn.len() == node_arg2.len() && node_fn.len() == node_arg3.len())
        && (hyp_lhs.len() == hyp_rhs.len() && step_tag.len() == step_lhs.len()))
        && ((step_tag.len() == step_rhs.len() && step_tag.len() == step_p1.len())
            && (step_tag.len() == step_p2.len() && step_tag.len() == step_p3.len() && root < step_tag.len()))
    {
        let count = root + 1usize;
        let mut k: usize = 0usize;
        let mut ok: bool = true;
        while k < count
            invariant (k as Nat) <= (count as Nat)
            invariant ok == cc_steps_prefix_ref(
                node_fn.view(), node_arg1.view(), node_arg2.view(), node_arg3.view(),
                hyp_lhs.view(), hyp_rhs.view(),
                step_tag.view(), step_lhs.view(), step_rhs.view(), step_p1.view(), step_p2.view(), step_p3.view(),
                k as Nat,
            )
            decreases count - k
        {
            ok = ok && cc_verify_step_native(
                node_fn, node_arg1, node_arg2, node_arg3, hyp_lhs, hyp_rhs,
                step_tag, step_lhs, step_rhs, step_p1, step_p2, step_p3, k,
            );
            k += 1usize;
        }
        ok && step_lhs[root] == goal_lhs && step_rhs[root] == goal_rhs
    } else { false }
}

pub law cc_check_equiv(
    node_fn: &[u32],
    node_arg1: &[u32],
    node_arg2: &[u32],
    node_arg3: &[u32],
    hyp_lhs: &[u32],
    hyp_rhs: &[u32],
    step_tag: &[u32],
    step_lhs: &[u32],
    step_rhs: &[u32],
    step_p1: &[u32],
    step_p2: &[u32],
    step_p3: &[u32],
    root: usize,
    goal_lhs: u32,
    goal_rhs: u32,
)
    ensures cc_verify_steps_native(
        node_fn, node_arg1, node_arg2, node_arg3, hyp_lhs, hyp_rhs,
        step_tag, step_lhs, step_rhs, step_p1, step_p2, step_p3, root, goal_lhs, goal_rhs,
    ) == cc_verify_steps_ref(
        node_fn.view(), node_arg1.view(), node_arg2.view(), node_arg3.view(),
        hyp_lhs.view(), hyp_rhs.view(),
        step_tag.view(), step_lhs.view(), step_rhs.view(), step_p1.view(), step_p2.view(), step_p3.view(),
        root as Nat, goal_lhs as Nat, goal_rhs as Nat,
    )
    by crush;

// =================================================================================================
// DOMAIN B — 4-STAGE BINARY PCC & WHOLE-IMAGE CHECKERS (Pairings 5-9)
// =================================================================================================

// Canonical compact IR opcodes shared across Stages 1-4
pub const OP_CHK_ADD: u32 = 10u32;
pub const OP_CHK_SUB: u32 = 11u32;
pub const OP_CHK_SHL: u32 = 12u32;
pub const OP_CHK_SHR: u32 = 13u32;
pub const OP_INDEX: u32 = 14u32;
pub const OP_INDEX32: u32 = 15u32;

pub const OP_WRAP_ADD: u32 = 20u32;
pub const OP_WRAP_SUB: u32 = 21u32;
pub const OP_WRAP_SHL: u32 = 22u32;
pub const OP_WRAP_SHR: u32 = 23u32;
pub const OP_INDEX_U: u32 = 24u32;
pub const OP_INDEX_U32: u32 = 25u32;

// Compact AArch64 decoded opcode class tags (aligned 1-for-1 with `AccelEquiv.lean::a64DecodeTagFast`)
pub const A64_TAG_INVALID: u32 = 0u32;
pub const A64_TAG_ALU_ADD: u32 = 1u32;
pub const A64_TAG_ALU_SUB: u32 = 2u32;
pub const A64_TAG_ALU_AND: u32 = 3u32;
pub const A64_TAG_ALU_OR: u32 = 4u32;
pub const A64_TAG_ALU_XOR: u32 = 5u32;
pub const A64_TAG_ADDS_REG: u32 = 6u32;
pub const A64_TAG_SUBS_REG: u32 = 7u32;
pub const A64_TAG_ADD_IMM: u32 = 8u32;
pub const A64_TAG_SUB_IMM: u32 = 9u32;
pub const A64_TAG_ADDS_IMM: u32 = 10u32;
pub const A64_TAG_SUBS_IMM: u32 = 11u32;
pub const A64_TAG_ALU_REG_SHIFTED: u32 = 12u32;
pub const A64_TAG_LDR_UOFF: u32 = 13u32;
pub const A64_TAG_STR_UOFF: u32 = 14u32;
pub const A64_TAG_LDR_REG: u32 = 15u32;
pub const A64_TAG_STR_REG: u32 = 16u32;
pub const A64_TAG_STP: u32 = 17u32;
pub const A64_TAG_LDP: u32 = 18u32;
pub const A64_TAG_CSEL: u32 = 19u32;
pub const A64_TAG_CSINC: u32 = 20u32;
pub const A64_TAG_MOVZ: u32 = 21u32;
pub const A64_TAG_MOVK: u32 = 22u32;
pub const A64_TAG_MADD: u32 = 23u32;
pub const A64_TAG_MSUB: u32 = 24u32;
pub const A64_TAG_UDIV: u32 = 25u32;
pub const A64_TAG_LSLV: u32 = 26u32;
pub const A64_TAG_LSRV: u32 = 27u32;
pub const A64_TAG_UBFM: u32 = 28u32;
pub const A64_TAG_EXT_WORD: u32 = 29u32;
pub const A64_TAG_BRANCH: u32 = 30u32;
pub const A64_TAG_CALL_BL: u32 = 31u32;
pub const A64_TAG_BCOND: u32 = 32u32;
pub const A64_TAG_CBZ: u32 = 33u32;
pub const A64_TAG_CBNZ: u32 = 34u32;
pub const A64_TAG_RET: u32 = 35u32;
pub const A64_TAG_NOP: u32 = 36u32;
pub const A64_TAG_BRK: u32 = 37u32;
pub const A64_TAG_SVC: u32 = 38u32;
pub const A64_TAG_BLR: u32 = 39u32;

// Relocation kinds (Pairing 9b)
pub const RELOC_A64_CALL26: u32 = 0u32;
pub const RELOC_A64_ADRP_ADD_LO12: u32 = 1u32;
pub const RELOC_A64_ADRP_LDR_LO12: u32 = 2u32;
pub const RELOC_X64_PC32: u32 = 3u32;
pub const RELOC_ABS64: u32 = 4u32;
pub const FIXUP_REBASE64: u32 = 1u32;
pub const FIXUP_BIND64: u32 = 2u32;

// ---- Shared IR Opcode Predicates ----------------------------------------------------------------

pub open(pub) ghost fn op_is_checked_ref(op: Nat) -> bool {
    op >= 10 && op <= 15
}

pub fn op_is_checked_native(op: u32) -> (r: bool)
    ensures r == op_is_checked_ref(op as Nat)
{
    op >= 10u32 && op <= 15u32
}

pub open(pub) ghost fn op_notrap_lower_ok_ref(src_op: Nat, mir_op: Nat) -> bool {
    src_op == mir_op
        || (src_op == 10 && mir_op == 20)
        || (src_op == 11 && mir_op == 21)
        || (src_op == 12 && mir_op == 22)
        || (src_op == 13 && mir_op == 23)
        || (src_op == 14 && mir_op == 24)
        || (src_op == 15 && mir_op == 25)
}

pub fn op_notrap_lower_ok_native(src_op: u32, mir_op: u32) -> (r: bool)
    ensures r == op_notrap_lower_ok_ref(src_op as Nat, mir_op as Nat)
{
    src_op == mir_op
        || (src_op == 10u32 && mir_op == 20u32)
        || (src_op == 11u32 && mir_op == 21u32)
        || (src_op == 12u32 && mir_op == 22u32)
        || (src_op == 13u32 && mir_op == 23u32)
        || (src_op == 14u32 && mir_op == 24u32)
        || (src_op == 15u32 && mir_op == 25u32)
}

// ---- Pairing 5: Stage 1 `accel_inst_check_core` <-> `inst_check_ref` ----------------------------

pub open(pub) ghost fn inst_ops_prefix_ref(
    src_ops: Seq<u32>, inst_ops: Seq<u32>, has_site: Seq<u8>, has_fact: Seq<u8>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        let sop = src_ops.index_at(i) as Nat;
        let iop = inst_ops.index_at(i) as Nat;
        let chk = op_is_checked_ref(sop);
        let site_ok = !chk || (has_site.index_at(i) != 0u8);
        let fact_ok = !chk || sop == iop || (has_fact.index_at(i) != 0u8);
        inst_ops_prefix_ref(src_ops, inst_ops, has_site, has_fact, i)
            && (op_notrap_lower_ok_ref(sop, iop) && site_ok && fact_ok)
    }
}

pub fn inst_ops_loop_native(
    src_ops: &[u32], inst_ops: &[u32], has_site: &[u8], has_fact: &[u8],
) -> (r: bool)
    requires inst_ops.len() == src_ops.len() && has_site.len() == src_ops.len() && has_fact.len() == src_ops.len()
    ensures r == inst_ops_prefix_ref(src_ops.view(), inst_ops.view(), has_site.view(), has_fact.view(), src_ops.view().len())
{
    let n = src_ops.len();
    let mut i: usize = 0usize;
    let mut ok: bool = true;
    while i < n
        invariant (i as Nat) <= src_ops.view().len()
        invariant ok == inst_ops_prefix_ref(src_ops.view(), inst_ops.view(), has_site.view(), has_fact.view(), i as Nat)
        decreases n - i
    {
        let sop = src_ops[i];
        let iop = inst_ops[i];
        let chk = op_is_checked_native(sop);
        let site_ok = !chk || (has_site[i] != 0u8);
        let fact_ok = !chk || sop == iop || (has_fact[i] != 0u8);
        ok = ok && (op_notrap_lower_ok_native(sop, iop) && site_ok && fact_ok);
        i += 1usize;
    }
    ok
}

pub open(pub) ghost fn inst_check_ref(
    src_arity: Nat,
    inst_arity: Nat,
    src_ret_arity: Nat,
    inst_ret_arity: Nat,
    src_ops: Seq<u32>,
    inst_ops: Seq<u32>,
    has_site: Seq<u8>,
    has_fact: Seq<u8>,
) -> bool {
    if inst_ops.len() == src_ops.len() && has_site.len() == src_ops.len() && has_fact.len() == src_ops.len() {
        src_arity == inst_arity
            && src_ret_arity == inst_ret_arity
            && inst_ops_prefix_ref(src_ops, inst_ops, has_site, has_fact, src_ops.len())
    } else {
        false
    }
}

pub fn accel_inst_check_core(
    src_arity: u32,
    inst_arity: u32,
    src_ret_arity: u32,
    inst_ret_arity: u32,
    src_ops: &[u32],
    inst_ops: &[u32],
    has_site: &[u8],
    has_fact: &[u8],
) -> (r: bool)
    ensures r == inst_check_ref(
        src_arity as Nat, inst_arity as Nat, src_ret_arity as Nat, inst_ret_arity as Nat,
        src_ops.view(), inst_ops.view(), has_site.view(), has_fact.view(),
    )
{
    let n = src_ops.len();
    if inst_ops.len() == n && has_site.len() == n && has_fact.len() == n {
        src_arity == inst_arity
            && src_ret_arity == inst_ret_arity
            && inst_ops_loop_native(src_ops, inst_ops, has_site, has_fact)
    } else {
        false
    }
}

pub law inst_check_equiv(
    src_arity: u32,
    inst_arity: u32,
    src_ret_arity: u32,
    inst_ret_arity: u32,
    src_ops: &[u32],
    inst_ops: &[u32],
    has_site: &[u8],
    has_fact: &[u8],
)
    ensures accel_inst_check_core(
        src_arity, inst_arity, src_ret_arity, inst_ret_arity, src_ops, inst_ops, has_site, has_fact,
    ) == inst_check_ref(
        src_arity as Nat, inst_arity as Nat, src_ret_arity as Nat, inst_ret_arity as Nat,
        src_ops.view(), inst_ops.view(), has_site.view(), has_fact.view(),
    )
    by crush;

// ---- Pairing 6: Stage 2 `accel_sim_core_mir_core` <-> `sim_core_mir_ref` ------------------------

pub open(pub) ghost fn check_store_live_safe_ref(
    r0_base: Nat, r0_len: Nat, r1_base: Nat, r1_len: Nat, kill_mask: Nat, live_out: Nat,
) -> bool {
    if (r0_base <= 0x7fff_ffff_ffff_ffff && r0_len <= 0x7fff_ffff_ffff_ffff)
        && (r1_base <= 0x7fff_ffff_ffff_ffff && r1_len <= 0x7fff_ffff_ffff_ffff)
    {
        let overlaps = (r0_base < r1_base + r1_len) && (r1_base < r0_base + r0_len);
        let req_b0 = (kill_mask & 1) == 1;
        let req_b1 = !overlaps || (((kill_mask >> 1) & 1) == 1);
        let disj = bv_bitwise64_ref(5, kill_mask, live_out) == 0;
        req_b0 && req_b1 && disj
    } else {
        false
    }
}

pub fn check_store_live_safe_native(
    r0_base: u64, r0_len: u64, r1_base: u64, r1_len: u64, kill_mask: u64, live_out: u64,
) -> (r: bool)
    ensures r == check_store_live_safe_ref(
        r0_base as Nat, r0_len as Nat, r1_base as Nat, r1_len as Nat,
        kill_mask as Nat, live_out as Nat,
    )
{
    if (r0_base <= 0x7fff_ffff_ffff_ffffu64 && r0_len <= 0x7fff_ffff_ffff_ffffu64)
        && (r1_base <= 0x7fff_ffff_ffff_ffffu64 && r1_len <= 0x7fff_ffff_ffff_ffffu64)
    {
        let overlaps = (r0_base < r1_base + r1_len) && (r1_base < r0_base + r0_len);
        let req_b0 = (kill_mask & 1u64) == 1u64;
        let req_b1 = !overlaps || (((kill_mask >> 1u32) & 1u64) == 1u64);
        let disj = bv_bitwise64_native(5u32, kill_mask, live_out) == 0u64;
        req_b0 && req_b1 && disj
    } else {
        false
    }
}

pub open(pub) ghost fn sim_cm_walk_prefix_ref(
    num_params: Nat,
    src_ops: Seq<u32>,
    mir_ops: Seq<u32>,
    walk_ops: Seq<u32>,
    has_fact: Seq<u8>,
    use_arg0: Seq<u32>,
    use_arg1: Seq<u32>,
    n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        let sop = src_ops.index_at(i) as Nat;
        let mop = mir_ops.index_at(i) as Nat;
        let wop = walk_ops.index_at(i) as Nat;
        let op_ok = op_notrap_lower_ok_ref(sop, mop)
            && (wop == mop || op_notrap_lower_ok_ref(sop, wop));
        let fact_ok = !op_is_checked_ref(sop) || sop == mop || (has_fact.index_at(i) != 0u8);
        let bound = num_params + i;
        let a0 = use_arg0.index_at(i) as Nat;
        let a1 = use_arg1.index_at(i) as Nat;
        let ssa_ok = (a0 == 0xffff_ffff || a0 < bound) && (a1 == 0xffff_ffff || a1 < bound);
        sim_cm_walk_prefix_ref(num_params, src_ops, mir_ops, walk_ops, has_fact, use_arg0, use_arg1, i)
            && (op_ok && fact_ok && ssa_ok)
    }
}

pub fn sim_cm_walk_loop_native(
    num_params: u32,
    src_ops: &[u32],
    mir_ops: &[u32],
    walk_ops: &[u32],
    has_fact: &[u8],
    use_arg0: &[u32],
    use_arg1: &[u32],
) -> (r: bool)
    requires num_params <= 65_536u32 && src_ops.len() <= 1_048_576usize
    requires mir_ops.len() == src_ops.len() && walk_ops.len() == src_ops.len()
    requires has_fact.len() == src_ops.len() && use_arg0.len() == src_ops.len() && use_arg1.len() == src_ops.len()
    ensures r == sim_cm_walk_prefix_ref(
        num_params as Nat, src_ops.view(), mir_ops.view(), walk_ops.view(),
        has_fact.view(), use_arg0.view(), use_arg1.view(), src_ops.view().len(),
    )
{
    let n = src_ops.len();
    let mut i: usize = 0usize;
    let mut ok: bool = true;
    while i < n
        invariant (i as Nat) <= src_ops.view().len()
        invariant ok == sim_cm_walk_prefix_ref(
            num_params as Nat, src_ops.view(), mir_ops.view(), walk_ops.view(),
            has_fact.view(), use_arg0.view(), use_arg1.view(), i as Nat,
        )
        decreases n - i
    {
        let sop = src_ops[i];
        let mop = mir_ops[i];
        let wop = walk_ops[i];
        let op_ok = op_notrap_lower_ok_native(sop, mop)
            && (wop == mop || op_notrap_lower_ok_native(sop, wop));
        let fact_ok = !op_is_checked_native(sop) || sop == mop || (has_fact[i] != 0u8);
        let bound = (num_params as usize) + i;
        let a0 = use_arg0[i];
        let a1 = use_arg1[i];
        let ssa_ok = (a0 == 0xffff_ffffu32 || (a0 as usize) < bound)
            && (a1 == 0xffff_ffffu32 || (a1 as usize) < bound);
        ok = ok && (op_ok && fact_ok && ssa_ok);
        i += 1usize;
    }
    ok
}

pub open(pub) ghost fn sim_cm_edges_prefix_ref(
    edge_target: Seq<u32>, edge_arg_cnt: Seq<u32>, blk_param_cnt: Seq<u32>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let e = n - 1;
        let tgt = edge_target.index_at(e) as Nat;
        let edge_ok = if tgt < blk_param_cnt.len() {
            edge_arg_cnt.index_at(e) == blk_param_cnt.index_at(tgt)
        } else {
            false
        };
        sim_cm_edges_prefix_ref(edge_target, edge_arg_cnt, blk_param_cnt, e) && edge_ok
    }
}

pub fn sim_cm_edges_loop_native(
    edge_target: &[u32], edge_arg_cnt: &[u32], blk_param_cnt: &[u32],
) -> (r: bool)
    requires edge_arg_cnt.len() == edge_target.len()
    ensures r == sim_cm_edges_prefix_ref(edge_target.view(), edge_arg_cnt.view(), blk_param_cnt.view(), edge_target.view().len())
{
    let n = edge_target.len();
    let mut e: usize = 0usize;
    let mut ok: bool = true;
    while e < n
        invariant (e as Nat) <= edge_target.view().len()
        invariant ok == sim_cm_edges_prefix_ref(edge_target.view(), edge_arg_cnt.view(), blk_param_cnt.view(), e as Nat)
        decreases n - e
    {
        let tgt = edge_target[e] as usize;
        let edge_ok = if tgt < blk_param_cnt.len() {
            edge_arg_cnt[e] == blk_param_cnt[tgt]
        } else {
            false
        };
        ok = ok && edge_ok;
        e += 1usize;
    }
    ok
}

pub open(pub) ghost fn sim_cm_walk_check_ref(
    num_params: Nat,
    src_ops: Seq<u32>,
    mir_ops: Seq<u32>,
    walk_ops: Seq<u32>,
    has_fact: Seq<u8>,
    use_arg0: Seq<u32>,
    use_arg1: Seq<u32>,
) -> bool {
    if ((num_params <= 65_536 && src_ops.len() <= 1_048_576)
        && (mir_ops.len() == src_ops.len() && walk_ops.len() == src_ops.len()))
        && (has_fact.len() == src_ops.len() && use_arg0.len() == src_ops.len() && use_arg1.len() == src_ops.len())
    {
        sim_cm_walk_prefix_ref(num_params, src_ops, mir_ops, walk_ops, has_fact, use_arg0, use_arg1, src_ops.len())
    } else {
        false
    }
}

pub fn sim_cm_walk_check_native(
    num_params: u32,
    src_ops: &[u32],
    mir_ops: &[u32],
    walk_ops: &[u32],
    has_fact: &[u8],
    use_arg0: &[u32],
    use_arg1: &[u32],
) -> (r: bool)
    ensures r == sim_cm_walk_check_ref(
        num_params as Nat, src_ops.view(), mir_ops.view(), walk_ops.view(),
        has_fact.view(), use_arg0.view(), use_arg1.view(),
    )
{
    let n = src_ops.len();
    if ((num_params <= 65_536u32 && n <= 1_048_576usize)
        && (mir_ops.len() == n && walk_ops.len() == n))
        && (has_fact.len() == n && use_arg0.len() == n && use_arg1.len() == n)
    {
        sim_cm_walk_loop_native(num_params, src_ops, mir_ops, walk_ops, has_fact, use_arg0, use_arg1)
    } else {
        false
    }
}

pub open(pub) ghost fn sim_cm_edges_check_ref(
    edge_target: Seq<u32>, edge_arg_cnt: Seq<u32>, blk_param_cnt: Seq<u32>,
) -> bool {
    if edge_arg_cnt.len() == edge_target.len() {
        sim_cm_edges_prefix_ref(edge_target, edge_arg_cnt, blk_param_cnt, edge_target.len())
    } else {
        false
    }
}

pub fn sim_cm_edges_check_native(
    edge_target: &[u32], edge_arg_cnt: &[u32], blk_param_cnt: &[u32],
) -> (r: bool)
    ensures r == sim_cm_edges_check_ref(edge_target.view(), edge_arg_cnt.view(), blk_param_cnt.view())
{
    if edge_arg_cnt.len() == edge_target.len() {
        sim_cm_edges_loop_native(edge_target, edge_arg_cnt, blk_param_cnt)
    } else {
        false
    }
}

pub open(pub) ghost fn sim_core_mir_ref(
    num_params: Nat,
    src_ops: Seq<u32>,
    mir_ops: Seq<u32>,
    walk_ops: Seq<u32>,
    has_fact: Seq<u8>,
    use_arg0: Seq<u32>,
    use_arg1: Seq<u32>,
    edge_target: Seq<u32>,
    edge_arg_cnt: Seq<u32>,
    blk_param_cnt: Seq<u32>,
    r0_base: Nat,
    r0_len: Nat,
    r1_base: Nat,
    r1_len: Nat,
    kill_mask: Nat,
    live_out: Nat,
) -> bool {
    sim_cm_walk_check_ref(num_params, src_ops, mir_ops, walk_ops, has_fact, use_arg0, use_arg1)
        && (sim_cm_edges_check_ref(edge_target, edge_arg_cnt, blk_param_cnt)
            && check_store_live_safe_ref(r0_base, r0_len, r1_base, r1_len, kill_mask, live_out))
}

pub fn accel_sim_core_mir_core(
    num_params: u32,
    src_ops: &[u32],
    mir_ops: &[u32],
    walk_ops: &[u32],
    has_fact: &[u8],
    use_arg0: &[u32],
    use_arg1: &[u32],
    edge_target: &[u32],
    edge_arg_cnt: &[u32],
    blk_param_cnt: &[u32],
    r0_base: u64,
    r0_len: u64,
    r1_base: u64,
    r1_len: u64,
    kill_mask: u64,
    live_out: u64,
) -> (r: bool)
    ensures r == sim_core_mir_ref(
        num_params as Nat, src_ops.view(), mir_ops.view(), walk_ops.view(),
        has_fact.view(), use_arg0.view(), use_arg1.view(),
        edge_target.view(), edge_arg_cnt.view(), blk_param_cnt.view(),
        r0_base as Nat, r0_len as Nat, r1_base as Nat, r1_len as Nat,
        kill_mask as Nat, live_out as Nat,
    )
{
    let walk_ok = sim_cm_walk_check_native(num_params, src_ops, mir_ops, walk_ops, has_fact, use_arg0, use_arg1);
    let edges_ok = sim_cm_edges_check_native(edge_target, edge_arg_cnt, blk_param_cnt);
    let store_ok = check_store_live_safe_native(r0_base, r0_len, r1_base, r1_len, kill_mask, live_out);
    walk_ok && (edges_ok && store_ok)
}

pub law sim_core_mir_equiv(
    num_params: u32,
    src_ops: &[u32],
    mir_ops: &[u32],
    walk_ops: &[u32],
    has_fact: &[u8],
    use_arg0: &[u32],
    use_arg1: &[u32],
    edge_target: &[u32],
    edge_arg_cnt: &[u32],
    blk_param_cnt: &[u32],
    r0_base: u64,
    r0_len: u64,
    r1_base: u64,
    r1_len: u64,
    kill_mask: u64,
    live_out: u64,
)
    ensures accel_sim_core_mir_core(
        num_params, src_ops, mir_ops, walk_ops, has_fact, use_arg0, use_arg1,
        edge_target, edge_arg_cnt, blk_param_cnt,
        r0_base, r0_len, r1_base, r1_len, kill_mask, live_out,
    ) == sim_core_mir_ref(
        num_params as Nat, src_ops.view(), mir_ops.view(), walk_ops.view(),
        has_fact.view(), use_arg0.view(), use_arg1.view(),
        edge_target.view(), edge_arg_cnt.view(), blk_param_cnt.view(),
        r0_base as Nat, r0_len as Nat, r1_base as Nat, r1_len as Nat,
        kill_mask as Nat, live_out as Nat,
    )
    by crush;

// ---- Pairing 7: Stage 3 `accel_sim_mir_a64_core` <-> `sim_mir_a64_ref` --------------------------

pub open(pub) ghost fn sim_ma_insns_prefix_ref(
    mir_ops: Seq<u32>, dst_regs: Seq<u32>, has_frame: bool, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        let mop = mir_ops.index_at(i) as Nat;
        let reg = dst_regs.index_at(i) as Nat;
        let no_chk = !op_is_checked_ref(mop);
        let reg_ok = reg <= 31 && (has_frame || reg < 19 || reg > 28);
        sim_ma_insns_prefix_ref(mir_ops, dst_regs, has_frame, i) && (no_chk && reg_ok)
    }
}

pub fn sim_ma_insns_check_native(mir_ops: &[u32], dst_regs: &[u32], has_frame: bool) -> (r: bool)
    ensures r == (if dst_regs.view().len() == mir_ops.view().len() {
        sim_ma_insns_prefix_ref(mir_ops.view(), dst_regs.view(), has_frame, mir_ops.view().len())
    } else { false })
{
    let n = mir_ops.len();
    if dst_regs.len() == n {
        let mut i: usize = 0usize;
        let mut ok: bool = true;
        while i < n
            invariant (i as Nat) <= mir_ops.view().len()
            invariant ok == sim_ma_insns_prefix_ref(mir_ops.view(), dst_regs.view(), has_frame, i as Nat)
            decreases n - i
        {
            let mop = mir_ops[i];
            let reg = dst_regs[i];
            let no_chk = !op_is_checked_native(mop);
            let reg_ok = reg <= 31u32 && (has_frame || reg < 19u32 || reg > 28u32);
            ok = ok && (no_chk && reg_ok);
            i += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn sim_ma_abi_ok_ref(
    written_regs_mask: Nat,
    saved_regs_mask: Nat,
    sp_addr: Nat,
    frame_bytes: Nat,
    probe_step: Nat,
    has_probe_loop: bool,
) -> bool {
    let written_cs = (written_regs_mask >> 19) & 0x3ff;
    let saved_cs = (saved_regs_mask >> 19) & 0x3ff;
    let cs_ok = bv_bitwise16_ref(5, written_cs, 0x3ff - saved_cs) == 0;
    let sp_ok = ((sp_addr & 15) == 0) && ((frame_bytes & 15) == 0);
    let probe_ok = frame_bytes <= 4096 || (has_probe_loop && probe_step > 0 && probe_step <= 4096);
    cs_ok && (sp_ok && probe_ok)
}

pub fn sim_ma_abi_ok_native(
    written_regs_mask: u64,
    saved_regs_mask: u64,
    sp_addr: u64,
    frame_bytes: u64,
    probe_step: u64,
    has_probe_loop: bool,
) -> (r: bool)
    ensures r == sim_ma_abi_ok_ref(
        written_regs_mask as Nat, saved_regs_mask as Nat,
        sp_addr as Nat, frame_bytes as Nat, probe_step as Nat, has_probe_loop,
    )
{
    let written_cs = (written_regs_mask >> 19u32) & 0x3ffu64;
    let saved_cs = (saved_regs_mask >> 19u32) & 0x3ffu64;
    let cs_ok = bv_bitwise16_native(5u32, written_cs, 0x3ffu64 - saved_cs) == 0u64;
    let sp_ok = ((sp_addr & 15u64) == 0u64) && ((frame_bytes & 15u64) == 0u64);
    let probe_ok = frame_bytes <= 4096u64 || (has_probe_loop && probe_step > 0u64 && probe_step <= 4096u64);
    cs_ok && (sp_ok && probe_ok)
}

pub open(pub) ghost fn sim_mir_a64_ref(
    mir_ops: Seq<u32>,
    dst_regs: Seq<u32>,
    has_frame: bool,
    written_regs_mask: Nat,
    saved_regs_mask: Nat,
    sp_addr: Nat,
    frame_bytes: Nat,
    probe_step: Nat,
    has_probe_loop: bool,
) -> bool {
    (if dst_regs.len() == mir_ops.len() {
        sim_ma_insns_prefix_ref(mir_ops, dst_regs, has_frame, mir_ops.len())
    } else { false })
        && sim_ma_abi_ok_ref(written_regs_mask, saved_regs_mask, sp_addr, frame_bytes, probe_step, has_probe_loop)
}

pub fn accel_sim_mir_a64_core(
    mir_ops: &[u32],
    dst_regs: &[u32],
    has_frame: bool,
    written_regs_mask: u64,
    saved_regs_mask: u64,
    sp_addr: u64,
    frame_bytes: u64,
    probe_step: u64,
    has_probe_loop: bool,
) -> (r: bool)
    ensures r == sim_mir_a64_ref(
        mir_ops.view(), dst_regs.view(), has_frame,
        written_regs_mask as Nat, saved_regs_mask as Nat,
        sp_addr as Nat, frame_bytes as Nat, probe_step as Nat, has_probe_loop,
    )
{
    sim_ma_insns_check_native(mir_ops, dst_regs, has_frame)
        && sim_ma_abi_ok_native(written_regs_mask, saved_regs_mask, sp_addr, frame_bytes, probe_step, has_probe_loop)
}

pub law sim_mir_a64_equiv(
    mir_ops: &[u32],
    dst_regs: &[u32],
    has_frame: bool,
    written_regs_mask: u64,
    saved_regs_mask: u64,
    sp_addr: u64,
    frame_bytes: u64,
    probe_step: u64,
    has_probe_loop: bool,
)
    ensures accel_sim_mir_a64_core(
        mir_ops, dst_regs, has_frame, written_regs_mask, saved_regs_mask,
        sp_addr, frame_bytes, probe_step, has_probe_loop,
    ) == sim_mir_a64_ref(
        mir_ops.view(), dst_regs.view(), has_frame,
        written_regs_mask as Nat, saved_regs_mask as Nat,
        sp_addr as Nat, frame_bytes as Nat, probe_step as Nat, has_probe_loop,
    )
    by crush;

// ---- Pairing 8: Stage 4 `a64_decode_tag_native` + `accel_layout_check_words` --------------------
// Covers ALL 23 clauses of `AccelEquiv.lean::a64DecodeTagFast` (`0..39`) bit-for-bit in exact priority order!

pub open(pub) ghost fn a64_decode_g1_ref(w: Nat) -> Nat {
    let b28_21 = (w >> 21) & 0xff;
    let b15_10 = (w >> 10) & 0x3f;
    let b28_23 = (w >> 23) & 0x3f;
    let b29_24 = (w >> 24) & 0x3f;
    let b31_26 = (w >> 26) & 0x3f;
    let b31_24 = (w >> 24) & 0xff;
    let b30 = (w >> 30) & 1;
    let b29 = (w >> 29) & 1;
    let opc_hi = (w >> 29) & 3;
    let opc_mem = (w >> 22) & 3;
    if b28_21 == 0x58 && b15_10 == 0 {
        if b30 == 1 && b29 == 1 { 7 }
        else if b30 == 1 { 2 }
        else if b29 == 1 { 6 }
        else { 1 }
    } else if b28_21 == 0x50 && b15_10 == 0 {
        if opc_hi == 0 { 3 }
        else if opc_hi == 1 { 4 }
        else if opc_hi == 2 { 5 }
        else { 29 }
    } else if b28_23 == 0x22 {
        if b30 == 1 && b29 == 1 { 11 }
        else if b30 == 1 { 9 }
        else if b29 == 1 { 10 }
        else { 8 }
    } else if b29_24 == 0x39 {
        if opc_mem == 0 { 14 }
        else if opc_mem == 1 { 13 }
        else { 0 }
    } else if b31_26 == 0x05 {
        30
    } else if b31_26 == 0x25 {
        31
    } else if b31_24 == 0x54 && ((w >> 4) & 1) == 0 {
        32
    } else {
        0
    }
}

pub fn a64_decode_g1_native(w: u32) -> (r: u32)
    ensures (r as Nat) == a64_decode_g1_ref(w as Nat)
{
    let b28_21 = (w >> 21u32) & 0xffu32;
    let b15_10 = (w >> 10u32) & 0x3fu32;
    let b28_23 = (w >> 23u32) & 0x3fu32;
    let b29_24 = (w >> 24u32) & 0x3fu32;
    let b31_26 = (w >> 26u32) & 0x3fu32;
    let b31_24 = (w >> 24u32) & 0xffu32;
    let b30 = (w >> 30u32) & 1u32;
    let b29 = (w >> 29u32) & 1u32;
    let opc_hi = (w >> 29u32) & 3u32;
    let opc_mem = (w >> 22u32) & 3u32;
    let res: u32 = if b28_21 == 0x58u32 && b15_10 == 0u32 {
        if b30 == 1u32 && b29 == 1u32 { 7u32 }
        else if b30 == 1u32 { 2u32 }
        else if b29 == 1u32 { 6u32 }
        else { 1u32 }
    } else if b28_21 == 0x50u32 && b15_10 == 0u32 {
        if opc_hi == 0u32 { 3u32 }
        else if opc_hi == 1u32 { 4u32 }
        else if opc_hi == 2u32 { 5u32 }
        else { 29u32 }
    } else if b28_23 == 0x22u32 {
        if b30 == 1u32 && b29 == 1u32 { 11u32 }
        else if b30 == 1u32 { 9u32 }
        else if b29 == 1u32 { 10u32 }
        else { 8u32 }
    } else if b29_24 == 0x39u32 {
        if opc_mem == 0u32 { 14u32 }
        else if opc_mem == 1u32 { 13u32 }
        else { 0u32 }
    } else if b31_26 == 0x05u32 {
        30u32
    } else if b31_26 == 0x25u32 {
        31u32
    } else if b31_24 == 0x54u32 && ((w >> 4u32) & 1u32) == 0u32 {
        32u32
    } else {
        0u32
    };
    res
}

pub open(pub) ghost fn a64_decode_g2_ref(w: Nat) -> Nat {
    let b28_23 = (w >> 23) & 0x3f;
    let opc_hi = (w >> 29) & 3;
    let b31_21 = (w >> 21) & 0x7ff;
    let lo5 = w & 0x1f;
    let b31_10 = (w >> 10) & 0x3f_ffff;
    let b30_16 = (w >> 16) & 0x7fff;
    let b28_24 = (w >> 24) & 0x1f;
    let b21 = (w >> 21) & 1;
    let sh2 = (w >> 22) & 3;
    let b31 = (w >> 31) & 1;
    let b22 = (w >> 22) & 1;
    let b15 = (w >> 15) & 1;
    let opc6 = (w >> 10) & 0x3f;
    if b28_23 == 0x25 {
        if b31 == 0 && b22 == 1 { 0 }
        else if opc_hi == 2 { 21 }
        else if opc_hi == 3 { 22 }
        else { 0 }
    } else if w == 0xd65f_03c0 {
        35
    } else if w == 0xd503_201f {
        36
    } else if b31_21 == 0x6a1 && lo5 == 0 {
        37
    } else if b31_21 == 0x6a0 && lo5 == 1 {
        38
    } else if b31_10 == 0x35_8fc0 && lo5 == 0 {
        39
    } else if b30_16 == 0x5ac0 {
        if opc6 == 0 || opc6 == 4 { 29 } else { 0 }
    } else if b28_24 == 0x0b && b21 == 0 {
        if sh2 < 3 && (b31 == 1 || b15 == 0) { 12 } else { 0 }
    } else {
        0
    }
}

pub fn a64_decode_g2_native(w: u32) -> (r: u32)
    ensures (r as Nat) == a64_decode_g2_ref(w as Nat)
{
    let b28_23 = (w >> 23u32) & 0x3fu32;
    let opc_hi = (w >> 29u32) & 3u32;
    let b31_21 = (w >> 21u32) & 0x7ffu32;
    let lo5 = w & 0x1fu32;
    let b31_10 = (w >> 10u32) & 0x3f_ffffu32;
    let b30_16 = (w >> 16u32) & 0x7fffu32;
    let b28_24 = (w >> 24u32) & 0x1fu32;
    let b21 = (w >> 21u32) & 1u32;
    let sh2 = (w >> 22u32) & 3u32;
    let b31 = (w >> 31u32) & 1u32;
    let b22 = (w >> 22u32) & 1u32;
    let b15 = (w >> 15u32) & 1u32;
    let opc6 = (w >> 10u32) & 0x3fu32;
    let res: u32 = if b28_23 == 0x25u32 {
        if b31 == 0u32 && b22 == 1u32 { 0u32 }
        else if opc_hi == 2u32 { 21u32 }
        else if opc_hi == 3u32 { 22u32 }
        else { 0u32 }
    } else if w == 0xd65f_03c0u32 {
        35u32
    } else if w == 0xd503_201fu32 {
        36u32
    } else if b31_21 == 0x6a1u32 && lo5 == 0u32 {
        37u32
    } else if b31_21 == 0x6a0u32 && lo5 == 1u32 {
        38u32
    } else if b31_10 == 0x35_8fc0u32 && lo5 == 0u32 {
        39u32
    } else if b30_16 == 0x5ac0u32 {
        if opc6 == 0u32 || opc6 == 4u32 { 29u32 } else { 0u32 }
    } else if b28_24 == 0x0bu32 && b21 == 0u32 {
        if sh2 < 3u32 && (b31 == 1u32 || b15 == 0u32) { 12u32 } else { 0u32 }
    } else {
        0u32
    };
    res
}

pub open(pub) ghost fn a64_decode_g3_ref(w: Nat) -> Nat {
    let b30_25 = (w >> 25) & 0x3f;
    let b29_24 = (w >> 24) & 0x3f;
    let b21 = (w >> 21) & 1;
    let b11_10 = (w >> 10) & 3;
    let opc_mem = (w >> 22) & 3;
    let b30_21 = (w >> 21) & 0x3ff;
    let b29_25 = (w >> 25) & 0x1f;
    let b31_30 = (w >> 30) & 3;
    let mode_b = (w >> 23) & 3;
    let b22 = (w >> 22) & 1;
    let b15 = (w >> 15) & 1;
    let op2 = (w >> 10) & 0x3f;
    let b30_23 = (w >> 23) & 0xff;
    let opt = (w >> 13) & 7;
    let rt1 = w & 0x1f;
    let rn = (w >> 5) & 0x1f;
    let rt2 = (w >> 10) & 0x1f;
    let b31 = (w >> 31) & 1;
    let b21_u = (w >> 21) & 1;
    if b30_25 == 0x1a {
        if ((w >> 24) & 1) == 1 { 34 } else { 33 }
    } else if b29_24 == 0x38 && b21 == 1 && b11_10 == 2 && opt == 3 {
        if opc_mem == 1 { 15 }
        else if opc_mem == 0 { 16 }
        else { 0 }
    } else if b30_21 == 0xd4 && b11_10 == 0 {
        19
    } else if b30_21 == 0xd4 && b11_10 == 1 {
        20
    } else if b29_25 == 0x14 {
        if (b22 == 1 && rt1 == rt2) || ((mode_b == 0 || mode_b == 1 || mode_b == 3) && rn < 31 && (rn == rt1 || rn == rt2)) { 0 }
        else if (b31_30 == 2 || b31_30 == 0) && (mode_b == 1 || mode_b == 2 || mode_b == 3) {
            if b22 == 1 { 18 } else { 17 }
        } else { 0 }
    } else if b30_21 == 0xd8 {
        if b15 == 1 { 24 } else { 23 }
    } else if b30_21 == 0xd6 {
        if op2 == 2 { 25 }
        else if op2 == 8 { 26 }
        else if op2 == 9 { 27 }
        else { 0 }
    } else if b30_23 == 0xa6 {
        if (b31 == 1 && b22 == 1) || (b31 == 0 && b22 == 0 && b21_u == 0 && b15 == 0) { 28 }
        else { 0 }
    } else {
        0
    }
}

pub fn a64_decode_g3_native(w: u32) -> (r: u32)
    ensures (r as Nat) == a64_decode_g3_ref(w as Nat)
{
    let b30_25 = (w >> 25u32) & 0x3fu32;
    let b29_24 = (w >> 24u32) & 0x3fu32;
    let b21 = (w >> 21u32) & 1u32;
    let b11_10 = (w >> 10u32) & 3u32;
    let opc_mem = (w >> 22u32) & 3u32;
    let b30_21 = (w >> 21u32) & 0x3ffu32;
    let b29_25 = (w >> 25u32) & 0x1fu32;
    let b31_30 = (w >> 30u32) & 3u32;
    let mode_b = (w >> 23u32) & 3u32;
    let b22 = (w >> 22u32) & 1u32;
    let b15 = (w >> 15u32) & 1u32;
    let op2 = (w >> 10u32) & 0x3fu32;
    let b30_23 = (w >> 23u32) & 0xffu32;
    let opt = (w >> 13u32) & 7u32;
    let rt1 = w & 0x1fu32;
    let rn = (w >> 5u32) & 0x1fu32;
    let rt2 = (w >> 10u32) & 0x1fu32;
    let b31 = (w >> 31u32) & 1u32;
    let b21_u = (w >> 21u32) & 1u32;
    let res: u32 = if b30_25 == 0x1au32 {
        if ((w >> 24u32) & 1u32) == 1u32 { 34u32 } else { 33u32 }
    } else if b29_24 == 0x38u32 && b21 == 1u32 && b11_10 == 2u32 && opt == 3u32 {
        if opc_mem == 1u32 { 15u32 }
        else if opc_mem == 0u32 { 16u32 }
        else { 0u32 }
    } else if b30_21 == 0xd4u32 && b11_10 == 0u32 {
        19u32
    } else if b30_21 == 0xd4u32 && b11_10 == 1u32 {
        20u32
    } else if b29_25 == 0x14u32 {
        if (b22 == 1u32 && rt1 == rt2) || ((mode_b == 0u32 || mode_b == 1u32 || mode_b == 3u32) && rn < 31u32 && (rn == rt1 || rn == rt2)) { 0u32 }
        else if (b31_30 == 2u32 || b31_30 == 0u32) && (mode_b == 1u32 || mode_b == 2u32 || mode_b == 3u32) {
            if b22 == 1u32 { 18u32 } else { 17u32 }
        } else { 0u32 }
    } else if b30_21 == 0xd8u32 {
        if b15 == 1u32 { 24u32 } else { 23u32 }
    } else if b30_21 == 0xd6u32 {
        if op2 == 2u32 { 25u32 }
        else if op2 == 8u32 { 26u32 }
        else if op2 == 9u32 { 27u32 }
        else { 0u32 }
    } else if b30_23 == 0xa6u32 {
        if (b31 == 1u32 && b22 == 1u32) || (b31 == 0u32 && b22 == 0u32 && b21_u == 0u32 && b15 == 0u32) { 28u32 }
        else { 0u32 }
    } else {
        0u32
    };
    res
}

pub open(pub) ghost fn a64_decode_g23_ref(w: Nat) -> Nat {
    let g2 = a64_decode_g2_ref(w);
    if g2 != 0 { g2 } else { a64_decode_g3_ref(w) }
}

pub fn a64_decode_g23_native(w: u32) -> (r: u32)
    ensures (r as Nat) == a64_decode_g23_ref(w as Nat)
{
    let g2 = a64_decode_g2_native(w);
    let g3 = a64_decode_g3_native(w);
    let res: u32 = if g2 != 0u32 { g2 } else { g3 };
    res
}

pub open(pub) ghost fn a64_decode_tag_ref(w: Nat) -> Nat {
    let g1 = a64_decode_g1_ref(w);
    if g1 != 0 { g1 } else { a64_decode_g23_ref(w) }
}

pub fn a64_decode_tag_native(word: u32) -> (r: u32)
    ensures (r as Nat) == a64_decode_tag_ref(word as Nat)
{
    let g1 = a64_decode_g1_native(word);
    let g23 = a64_decode_g23_native(word);
    let res: u32 = if g1 != 0u32 { g1 } else { g23 };
    res
}

pub open(pub) ghost fn a64_decode_brk_imm_ref(w: Nat) -> Nat {
    if a64_decode_tag_ref(w) == 37 { (w >> 5) & 0xffff } else { 0x1_0000 }
}

pub fn a64_decode_brk_imm_native(word: u32) -> (r: u32)
    ensures (r as Nat) == a64_decode_brk_imm_ref(word as Nat)
{
    let tag = a64_decode_tag_native(word);
    let res: u32 = if tag == 37u32 { (word >> 5u32) & 0xffffu32 } else { 0x1_0000u32 };
    res
}

pub open(pub) ghost fn layout_words_prefix_ref(
    require_no_brk: bool, words: Seq<u32>, expected_tags: Seq<u32>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        let tag = a64_decode_tag_ref(words.index_at(i) as Nat);
        let word_ok = tag != 0 && tag == (expected_tags.index_at(i) as Nat) && (!require_no_brk || tag != 37);
        layout_words_prefix_ref(require_no_brk, words, expected_tags, i) && word_ok
    }
}

pub fn layout_words_loop_native(require_no_brk: bool, words: &[u32], expected_tags: &[u32]) -> (r: bool)
    ensures r == (if expected_tags.view().len() == words.view().len() && words.view().len() > 0 {
        layout_words_prefix_ref(require_no_brk, words.view(), expected_tags.view(), words.view().len())
    } else { false })
{
    let n = words.len();
    if expected_tags.len() == n && n > 0usize {
        let mut i: usize = 0usize;
        let mut ok: bool = true;
        while i < n
            invariant (i as Nat) <= words.view().len()
            invariant ok == layout_words_prefix_ref(require_no_brk, words.view(), expected_tags.view(), i as Nat)
            decreases n - i
        {
            let tag = a64_decode_tag_native(words[i]);
            let word_ok = tag != 0u32 && tag == expected_tags[i] && (!require_no_brk || tag != 37u32);
            ok = ok && word_ok;
            i += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn layout_traps_prefix_ref(
    words: Seq<u32>, trap_widx: Seq<usize>, trap_imms: Seq<u32>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let t = n - 1;
        let widx = trap_widx.index_at(t) as Nat;
        let trap_ok = if widx < words.len() {
            let w = words.index_at(widx) as Nat;
            a64_decode_tag_ref(w) == 37 && a64_decode_brk_imm_ref(w) == (trap_imms.index_at(t) as Nat)
        } else {
            false
        };
        layout_traps_prefix_ref(words, trap_widx, trap_imms, t) && trap_ok
    }
}

pub fn layout_traps_loop_native(words: &[u32], trap_widx: &[usize], trap_imms: &[u32]) -> (r: bool)
    ensures r == (if trap_imms.view().len() == trap_widx.view().len() {
        layout_traps_prefix_ref(words.view(), trap_widx.view(), trap_imms.view(), trap_widx.view().len())
    } else { false })
{
    let n = trap_widx.len();
    if trap_imms.len() == n {
        let mut t: usize = 0usize;
        let mut ok: bool = true;
        while t < n
            invariant (t as Nat) <= trap_widx.view().len()
            invariant ok == layout_traps_prefix_ref(words.view(), trap_widx.view(), trap_imms.view(), t as Nat)
            decreases n - t
        {
            let widx = trap_widx[t];
            let trap_ok = if widx < words.len() {
                let w = words[widx];
                a64_decode_tag_native(w) == 37u32 && a64_decode_brk_imm_native(w) == trap_imms[t]
            } else {
                false
            };
            ok = ok && trap_ok;
            t += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn layout_check_words_ref(
    perm_rx: bool,
    require_no_brk: bool,
    words: Seq<u32>,
    expected_tags: Seq<u32>,
    trap_widx: Seq<usize>,
    trap_imms: Seq<u32>,
) -> bool {
    perm_rx
        && ((if expected_tags.len() == words.len() && words.len() > 0 {
                layout_words_prefix_ref(require_no_brk, words, expected_tags, words.len())
            } else { false })
            && (if trap_imms.len() == trap_widx.len() {
                layout_traps_prefix_ref(words, trap_widx, trap_imms, trap_widx.len())
            } else { false }))
}

pub fn accel_layout_check_words(
    perm_rx: bool,
    require_no_brk: bool,
    words: &[u32],
    expected_tags: &[u32],
    trap_widx: &[usize],
    trap_imms: &[u32],
) -> (r: bool)
    ensures r == layout_check_words_ref(
        perm_rx, require_no_brk, words.view(), expected_tags.view(), trap_widx.view(), trap_imms.view(),
    )
{
    let words_ok = layout_words_loop_native(require_no_brk, words, expected_tags);
    let traps_ok = layout_traps_loop_native(words, trap_widx, trap_imms);
    perm_rx && (words_ok && traps_ok)
}

pub law a64_layout_decode_equiv(
    word: u32,
    perm_rx: bool,
    require_no_brk: bool,
    words: &[u32],
    expected_tags: &[u32],
    trap_widx: &[usize],
    trap_imms: &[u32],
)
    ensures (a64_decode_tag_native(word) as Nat) == a64_decode_tag_ref(word as Nat)
        && accel_layout_check_words(perm_rx, require_no_brk, words, expected_tags, trap_widx, trap_imms)
            == layout_check_words_ref(
                perm_rx, require_no_brk, words.view(), expected_tags.view(), trap_widx.view(), trap_imms.view(),
            )
    by crush;

// ---- Pairing 9a: Whole-Image `accel_pcb_wf_core` <-> `pcb_wf_ref` -------------------------------

pub open(pub) ghost fn wf_types_prefix_ref(
    child_ty: Seq<u32>, has_child: Seq<u8>, is_lin: Seq<u8>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let t = n - 1;
        let step_ok = if has_child.index_at(t) == 0u8 {
            true
        } else {
            let c = child_ty.index_at(t) as Nat;
            if c < t {
                (is_lin.index_at(c) == 0u8) || (is_lin.index_at(t) != 0u8)
            } else {
                false
            }
        };
        wf_types_prefix_ref(child_ty, has_child, is_lin, t) && step_ok
    }
}

pub fn wf_types_native(child_ty: &[u32], has_child: &[u8], is_lin: &[u8]) -> (r: bool)
    ensures r == (if has_child.view().len() == child_ty.view().len() && is_lin.view().len() == child_ty.view().len() {
        wf_types_prefix_ref(child_ty.view(), has_child.view(), is_lin.view(), child_ty.view().len())
    } else { false })
{
    let n = child_ty.len();
    if has_child.len() == n && is_lin.len() == n {
        let mut t: usize = 0usize;
        let mut ok: bool = true;
        while t < n
            invariant (t as Nat) <= child_ty.view().len()
            invariant ok == wf_types_prefix_ref(child_ty.view(), has_child.view(), is_lin.view(), t as Nat)
            decreases n - t
        {
            let step_ok = if has_child[t] == 0u8 {
                true
            } else {
                let c = child_ty[t] as usize;
                if c < t {
                    (is_lin[c] == 0u8) || (is_lin[t] != 0u8)
                } else {
                    false
                }
            };
            ok = ok && step_ok;
            t += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn wf_linear_count_ref(uses: Seq<u32>, tok: Nat, n: Nat) -> Nat
    decreases n
{
    if n == 0 {
        0
    } else {
        let i = n - 1;
        wf_linear_count_ref(uses, tok, i) + (if (uses.index_at(i) as Nat) == tok { 1 } else { 0 })
    }
}

pub fn wf_linear_count_native(uses: &[u32], tok: u32) -> (r: usize)
    requires uses.len() <= 65_536usize
    ensures (r as Nat) == wf_linear_count_ref(uses.view(), tok as Nat, uses.view().len())
{
    let n = uses.len();
    let mut i: usize = 0usize;
    let mut cnt: usize = 0usize;
    while i < n
        invariant (i as Nat) <= uses.view().len()
        invariant cnt <= i
        invariant (cnt as Nat) == wf_linear_count_ref(uses.view(), tok as Nat, i as Nat)
        decreases n - i
    {
        cnt = cnt + (if uses[i] == tok { 1usize } else { 0usize });
        i += 1usize;
    }
    cnt
}

pub open(pub) ghost fn wf_linear_tokens_prefix_ref(linear_mask: Nat, uses: Seq<u32>, b: Nat) -> bool
    decreases b
{
    if b == 0 {
        true
    } else {
        let k = b - 1;
        let is_lin = ((linear_mask >> k) & 1) == 1;
        let bit_ok = !is_lin || (wf_linear_count_ref(uses, k, uses.len()) == 1);
        wf_linear_tokens_prefix_ref(linear_mask, uses, k) && bit_ok
    }
}

pub fn wf_linear_tokens_native(linear_mask: u64, uses: &[u32], num_toks: u32) -> (r: bool)
    ensures r == (if uses.view().len() <= 65_536 && (num_toks as Nat) <= 64 {
        wf_linear_tokens_prefix_ref(linear_mask as Nat, uses.view(), num_toks as Nat)
    } else { false })
{
    if uses.len() <= 65_536usize && num_toks <= 64u32 {
        let mut b: u32 = 0u32;
        let mut ok: bool = true;
        while b < num_toks
            invariant (b as Nat) <= (num_toks as Nat)
            invariant ok == wf_linear_tokens_prefix_ref(linear_mask as Nat, uses.view(), b as Nat)
            decreases num_toks - b
        {
            let is_lin = ((linear_mask >> b) & 1u64) == 1u64;
            let bit_ok = !is_lin || (wf_linear_count_native(uses, b) == 1usize);
            ok = ok && bit_ok;
            b += 1u32;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn wf_cutset_prefix_ref(
    edge_src: Seq<u32>, edge_dst: Seq<u32>, is_cut_edge: Seq<u8>, blk_rank: Seq<u32>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let e = n - 1;
        let s = edge_src.index_at(e) as Nat;
        let d = edge_dst.index_at(e) as Nat;
        let edge_ok = if s < blk_rank.len() && d < blk_rank.len() {
            (is_cut_edge.index_at(e) != 0u8)
                || ((blk_rank.index_at(s) as Nat) < (blk_rank.index_at(d) as Nat))
        } else {
            false
        };
        wf_cutset_prefix_ref(edge_src, edge_dst, is_cut_edge, blk_rank, e) && edge_ok
    }
}

pub fn wf_cutset_ranks_native(
    edge_src: &[u32], edge_dst: &[u32], is_cut_edge: &[u8], blk_rank: &[u32],
) -> (r: bool)
    ensures r == (if edge_dst.view().len() == edge_src.view().len() && is_cut_edge.view().len() == edge_src.view().len() {
        wf_cutset_prefix_ref(edge_src.view(), edge_dst.view(), is_cut_edge.view(), blk_rank.view(), edge_src.view().len())
    } else { false })
{
    let n = edge_src.len();
    if edge_dst.len() == n && is_cut_edge.len() == n {
        let mut e: usize = 0usize;
        let mut ok: bool = true;
        while e < n
            invariant (e as Nat) <= edge_src.view().len()
            invariant ok == wf_cutset_prefix_ref(edge_src.view(), edge_dst.view(), is_cut_edge.view(), blk_rank.view(), e as Nat)
            decreases n - e
        {
            let s = edge_src[e] as usize;
            let d = edge_dst[e] as usize;
            let edge_ok = if s < blk_rank.len() && d < blk_rank.len() {
                (is_cut_edge[e] != 0u8) || (blk_rank[s] < blk_rank[d])
            } else {
                false
            };
            ok = ok && edge_ok;
            e += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn wf_externs_prefix_ref(
    ext_returns_tok: Seq<u8>, ext_has_fresh_post: Seq<u8>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let e = n - 1;
        wf_externs_prefix_ref(ext_returns_tok, ext_has_fresh_post, e)
            && ((ext_returns_tok.index_at(e) == 0u8) || (ext_has_fresh_post.index_at(e) != 0u8))
    }
}

pub fn wf_extern_freshness_native(ext_returns_tok: &[u8], ext_has_fresh_post: &[u8]) -> (r: bool)
    ensures r == (if ext_has_fresh_post.view().len() == ext_returns_tok.view().len() {
        wf_externs_prefix_ref(ext_returns_tok.view(), ext_has_fresh_post.view(), ext_returns_tok.view().len())
    } else { false })
{
    let n = ext_returns_tok.len();
    if ext_has_fresh_post.len() == n {
        let mut e: usize = 0usize;
        let mut ok: bool = true;
        while e < n
            invariant (e as Nat) <= ext_returns_tok.view().len()
            invariant ok == wf_externs_prefix_ref(ext_returns_tok.view(), ext_has_fresh_post.view(), e as Nat)
            decreases n - e
        {
            ok = ok && ((ext_returns_tok[e] == 0u8) || (ext_has_fresh_post[e] != 0u8));
            e += 1usize;
        }
        ok
    } else {
        false
    }
}

/// Every required site is covered: `required AND NOT covered` is zero over 64-bit site sets.
pub open(pub) ghost fn wf_sites_coverage_ref(required_sites_mask: u64, covered_sites_mask: u64) -> bool {
    bv_bitwise64_ref(5, required_sites_mask as Nat, !covered_sites_mask as Nat) == 0
}

pub fn wf_sites_coverage_native(required_sites_mask: u64, covered_sites_mask: u64) -> (r: bool)
    ensures r == wf_sites_coverage_ref(required_sites_mask, covered_sites_mask)
{
    bv_bitwise64_native(5u32, required_sites_mask, 0xffff_ffff_ffff_ffffu64 - covered_sites_mask) == 0u64
}

pub open(pub) ghost fn pcb_wf_ref(
    child_ty: Seq<u32>,
    has_child: Seq<u8>,
    is_lin: Seq<u8>,
    linear_mask: Nat,
    uses: Seq<u32>,
    num_toks: Nat,
    edge_src: Seq<u32>,
    edge_dst: Seq<u32>,
    is_cut_edge: Seq<u8>,
    blk_rank: Seq<u32>,
    ext_returns_tok: Seq<u8>,
    ext_has_fresh_post: Seq<u8>,
    required_sites_mask: u64,
    covered_sites_mask: u64,
) -> bool {
    let t_ok = if has_child.len() == child_ty.len() && is_lin.len() == child_ty.len() {
        wf_types_prefix_ref(child_ty, has_child, is_lin, child_ty.len())
    } else { false };
    let l_ok = if uses.len() <= 65_536 && num_toks <= 64 {
        wf_linear_tokens_prefix_ref(linear_mask, uses, num_toks)
    } else { false };
    let c_ok = if edge_dst.len() == edge_src.len() && is_cut_edge.len() == edge_src.len() {
        wf_cutset_prefix_ref(edge_src, edge_dst, is_cut_edge, blk_rank, edge_src.len())
    } else { false };
    let e_ok = if ext_has_fresh_post.len() == ext_returns_tok.len() {
        wf_externs_prefix_ref(ext_returns_tok, ext_has_fresh_post, ext_returns_tok.len())
    } else { false };
    let s_ok = wf_sites_coverage_ref(required_sites_mask, covered_sites_mask);
    (t_ok && l_ok) && (c_ok && (e_ok && s_ok))
}

pub fn accel_pcb_wf_core(
    child_ty: &[u32],
    has_child: &[u8],
    is_lin: &[u8],
    linear_mask: u64,
    uses: &[u32],
    num_toks: u32,
    edge_src: &[u32],
    edge_dst: &[u32],
    is_cut_edge: &[u8],
    blk_rank: &[u32],
    ext_returns_tok: &[u8],
    ext_has_fresh_post: &[u8],
    required_sites_mask: u64,
    covered_sites_mask: u64,
) -> (r: bool)
    ensures r == pcb_wf_ref(
        child_ty.view(), has_child.view(), is_lin.view(),
        linear_mask as Nat, uses.view(), num_toks as Nat,
        edge_src.view(), edge_dst.view(), is_cut_edge.view(), blk_rank.view(),
        ext_returns_tok.view(), ext_has_fresh_post.view(),
        required_sites_mask, covered_sites_mask,
    )
{
    let t_ok = wf_types_native(child_ty, has_child, is_lin);
    let l_ok = wf_linear_tokens_native(linear_mask, uses, num_toks);
    let c_ok = wf_cutset_ranks_native(edge_src, edge_dst, is_cut_edge, blk_rank);
    let e_ok = wf_extern_freshness_native(ext_returns_tok, ext_has_fresh_post);
    let s_ok = wf_sites_coverage_native(required_sites_mask, covered_sites_mask);
    (t_ok && l_ok) && (c_ok && (e_ok && s_ok))
}

pub law pcb_wf_equiv(
    child_ty: &[u32],
    has_child: &[u8],
    is_lin: &[u8],
    linear_mask: u64,
    uses: &[u32],
    num_toks: u32,
    edge_src: &[u32],
    edge_dst: &[u32],
    is_cut_edge: &[u8],
    blk_rank: &[u32],
    ext_returns_tok: &[u8],
    ext_has_fresh_post: &[u8],
    required_sites_mask: u64,
    covered_sites_mask: u64,
)
    ensures accel_pcb_wf_core(
        child_ty, has_child, is_lin, linear_mask, uses, num_toks,
        edge_src, edge_dst, is_cut_edge, blk_rank,
        ext_returns_tok, ext_has_fresh_post, required_sites_mask, covered_sites_mask,
    ) == pcb_wf_ref(
        child_ty.view(), has_child.view(), is_lin.view(),
        linear_mask as Nat, uses.view(), num_toks as Nat,
        edge_src.view(), edge_dst.view(), is_cut_edge.view(), blk_rank.view(),
        ext_returns_tok.view(), ext_has_fresh_post.view(),
        required_sites_mask, covered_sites_mask,
    )
    by crush;

// ---- Pairing 9b: Whole-Image `accel_link_check_core` <-> `link_check_ref` -----------------------

pub open(pub) ghost fn wf_seg_disjoint_prefix_ref(
    va: Nat, ms: Nat, seg_vaddr: Seq<u64>, seg_memsz: Seq<u64>, j: Nat,
) -> bool
    decreases j
{
    if j == 0 {
        true
    } else {
        let k = j - 1;
        let vk = seg_vaddr.index_at(k) as Nat;
        let mk = seg_memsz.index_at(k) as Nat;
        let pair_ok = if (va <= 0x7fff_ffff_ffff_ffff && ms <= 0x7fff_ffff_ffff_ffff)
            && (vk <= 0x7fff_ffff_ffff_ffff && mk <= 0x7fff_ffff_ffff_ffff)
        {
            (va + ms <= vk) || (vk + mk <= va)
        } else {
            false
        };
        wf_seg_disjoint_prefix_ref(va, ms, seg_vaddr, seg_memsz, k) && pair_ok
    }
}

pub fn wf_seg_disjoint_native(
    va: u64, ms: u64, seg_vaddr: &[u64], seg_memsz: &[u64], limit: usize,
) -> (r: bool)
    requires limit <= seg_vaddr.len() && seg_memsz.len() == seg_vaddr.len()
    ensures r == wf_seg_disjoint_prefix_ref(va as Nat, ms as Nat, seg_vaddr.view(), seg_memsz.view(), limit as Nat)
{
    let mut k: usize = 0usize;
    let mut ok: bool = true;
    while k < limit
        invariant (k as Nat) <= (limit as Nat)
        invariant ok == wf_seg_disjoint_prefix_ref(va as Nat, ms as Nat, seg_vaddr.view(), seg_memsz.view(), k as Nat)
        decreases limit - k
    {
        let vk = seg_vaddr[k];
        let mk = seg_memsz[k];
        let pair_ok = if (va <= 0x7fff_ffff_ffff_ffffu64 && ms <= 0x7fff_ffff_ffff_ffffu64)
            && (vk <= 0x7fff_ffff_ffff_ffffu64 && mk <= 0x7fff_ffff_ffff_ffffu64)
        {
            (va + ms <= vk) || (vk + mk <= va)
        } else {
            false
        };
        ok = ok && pair_ok;
        k += 1usize;
    }
    ok
}

pub open(pub) ghost fn wf_segs_prefix_ref(
    seg_vaddr: Seq<u64>, seg_filesz: Seq<u64>, seg_memsz: Seq<u64>, n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        let va = seg_vaddr.index_at(i) as Nat;
        let fs = seg_filesz.index_at(i) as Nat;
        let ms = seg_memsz.index_at(i) as Nat;
        let seg_ok = ((va & 4095) == 0 && fs <= ms)
            && (va <= 0x7fff_ffff_ffff_ffff && ms <= 0x7fff_ffff_ffff_ffff)
            && wf_seg_disjoint_prefix_ref(va, ms, seg_vaddr, seg_memsz, i);
        wf_segs_prefix_ref(seg_vaddr, seg_filesz, seg_memsz, i) && seg_ok
    }
}

pub fn wf_segs_native(seg_vaddr: &[u64], seg_filesz: &[u64], seg_memsz: &[u64]) -> (r: bool)
    ensures r == (if seg_filesz.view().len() == seg_vaddr.view().len() && seg_memsz.view().len() == seg_vaddr.view().len() {
        wf_segs_prefix_ref(seg_vaddr.view(), seg_filesz.view(), seg_memsz.view(), seg_vaddr.view().len())
    } else { false })
{
    let n = seg_vaddr.len();
    if seg_filesz.len() == n && seg_memsz.len() == n {
        let mut i: usize = 0usize;
        let mut ok: bool = true;
        while i < n
            invariant (i as Nat) <= seg_vaddr.view().len()
            invariant ok == wf_segs_prefix_ref(seg_vaddr.view(), seg_filesz.view(), seg_memsz.view(), i as Nat)
            decreases n - i
        {
            let va = seg_vaddr[i];
            let fs = seg_filesz[i];
            let ms = seg_memsz[i];
            let seg_ok = ((va & 4095u64) == 0u64 && fs <= ms)
                && (va <= 0x7fff_ffff_ffff_ffffu64 && ms <= 0x7fff_ffff_ffff_ffffu64)
                && wf_seg_disjoint_native(va, ms, seg_vaddr, seg_memsz, i);
            ok = ok && seg_ok;
            i += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn wf_funid_absent_prefix_ref(fid: Nat, fun_ids: Seq<u64>, j: Nat) -> bool
    decreases j
{
    if j == 0 {
        true
    } else {
        let k = j - 1;
        wf_funid_absent_prefix_ref(fid, fun_ids, k) && ((fun_ids.index_at(k) as Nat) != fid)
    }
}

pub fn wf_funid_absent_native(fid: u64, fun_ids: &[u64], limit: usize) -> (r: bool)
    requires limit <= fun_ids.len()
    ensures r == wf_funid_absent_prefix_ref(fid as Nat, fun_ids.view(), limit as Nat)
{
    let mut k: usize = 0usize;
    let mut ok: bool = true;
    while k < limit
        invariant (k as Nat) <= (limit as Nat)
        invariant ok == wf_funid_absent_prefix_ref(fid as Nat, fun_ids.view(), k as Nat)
        decreases limit - k
    {
        ok = ok && (fun_ids[k] != fid);
        k += 1usize;
    }
    ok
}

pub open(pub) ghost fn wf_funids_unique_prefix_ref(fun_ids: Seq<u64>, n: Nat) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        wf_funids_unique_prefix_ref(fun_ids, i)
            && wf_funid_absent_prefix_ref(fun_ids.index_at(i) as Nat, fun_ids, i)
    }
}

pub fn wf_funids_unique_native(fun_ids: &[u64]) -> (r: bool)
    ensures r == wf_funids_unique_prefix_ref(fun_ids.view(), fun_ids.view().len())
{
    let n = fun_ids.len();
    let mut i: usize = 0usize;
    let mut ok: bool = true;
    while i < n
        invariant (i as Nat) <= fun_ids.view().len()
        invariant ok == wf_funids_unique_prefix_ref(fun_ids.view(), i as Nat)
        decreases n - i
    {
        ok = ok && wf_funid_absent_native(fun_ids[i], fun_ids, i);
        i += 1usize;
    }
    ok
}

pub open(pub) ghost fn link_adrp_page_ok_ref(word0: Nat, site_addr: Nat, target_addr: Nat) -> bool {
    let is_adrp = ((word0 >> 31) & 1) == 1 && ((word0 >> 24) & 0x1f) == 0x10;
    let rd = word0 & 0x1f;
    let immlo = (word0 >> 29) & 3;
    let immhi = (word0 >> 5) & 0x7_ffff;
    let imm21 = immhi * 4 + immlo;
    let site_pg = (site_addr >> 12) & 0x000f_ffff_ffff_ffff;
    let target_pg = (target_addr >> 12) & 0x000f_ffff_ffff_ffff;
    let page_ok = if imm21 < 0x0010_0000 {
        site_pg + imm21 == target_pg
    } else {
        let back_pg = 0x0020_0000 - imm21;
        site_pg >= back_pg && site_pg - back_pg == target_pg
    };
    is_adrp && rd < 31 && page_ok
}

pub fn link_adrp_page_ok_native(word0: u32, site_addr: u64, target_addr: u64) -> (r: bool)
    ensures r == link_adrp_page_ok_ref(word0 as Nat, site_addr as Nat, target_addr as Nat)
{
    let is_adrp = ((word0 >> 31u32) & 1u32) == 1u32 && ((word0 >> 24u32) & 0x1fu32) == 0x10u32;
    let rd = word0 & 0x1fu32;
    let immlo = ((word0 >> 29u32) & 3u32) as u64;
    let immhi = ((word0 >> 5u32) & 0x7_ffffu32) as u64;
    let imm21 = immhi * 4u64 + immlo;
    let site_pg = (site_addr >> 12u32) & 0x000f_ffff_ffff_ffffu64;
    let target_pg = (target_addr >> 12u32) & 0x000f_ffff_ffff_ffffu64;
    let page_ok: bool = if imm21 < 0x0010_0000u64 {
        site_pg + imm21 == target_pg
    } else {
        let back_pg = 0x0020_0000u64 - imm21;
        site_pg >= back_pg && site_pg - back_pg == target_pg
    };
    is_adrp && rd < 31u32 && page_ok
}

pub open(pub) ghost fn link_reloc_call26_ref(word0: Nat, site_addr: Nat, target_addr: Nat) -> bool {
    let op6 = (word0 >> 26) & 0x3f;
    let imm26 = word0 & 0x03ff_ffff;
    let disp_ok = if imm26 < 0x0200_0000 {
        site_addr <= 0x7fff_ffff_ffff_ffff && site_addr + imm26 * 4 == target_addr
    } else {
        let back = (0x0400_0000 - imm26) * 4;
        site_addr >= back && site_addr - back == target_addr
    };
    (op6 == 0x25 || op6 == 0x05) && (site_addr & 3) == 0 && (target_addr & 3) == 0 && disp_ok
}

pub fn link_reloc_call26_native(word0: u32, site_addr: u64, target_addr: u64) -> (r: bool)
    ensures r == link_reloc_call26_ref(word0 as Nat, site_addr as Nat, target_addr as Nat)
{
    let op6 = (word0 >> 26u32) & 0x3fu32;
    let imm26 = (word0 & 0x03ff_ffffu32) as u64;
    let disp_ok: bool = if imm26 < 0x0200_0000u64 {
        site_addr <= 0x7fff_ffff_ffff_ffffu64 && site_addr + imm26 * 4u64 == target_addr
    } else {
        let back = (0x0400_0000u64 - imm26) * 4u64;
        site_addr >= back && site_addr - back == target_addr
    };
    (op6 == 0x25u32 || op6 == 0x05u32) && (site_addr & 3u64) == 0u64 && (target_addr & 3u64) == 0u64 && disp_ok
}

pub open(pub) ghost fn link_reloc_adrp_add_ref(word0: Nat, word1: Nat, site_addr: Nat, target_addr: Nat) -> bool {
    let rd = word0 & 0x1f;
    let is_add = ((word1 >> 22) & 0x3ff) == 0x244;
    let rn = (word1 >> 5) & 0x1f;
    let lo12 = (word1 >> 10) & 0xfff;
    link_adrp_page_ok_ref(word0, site_addr, target_addr)
        && (is_add && rn == rd && (target_addr & 4095) == lo12)
}

pub fn link_reloc_adrp_add_native(word0: u32, word1: u32, site_addr: u64, target_addr: u64) -> (r: bool)
    ensures r == link_reloc_adrp_add_ref(word0 as Nat, word1 as Nat, site_addr as Nat, target_addr as Nat)
{
    let rd = word0 & 0x1fu32;
    let is_add = ((word1 >> 22u32) & 0x3ffu32) == 0x244u32;
    let rn = (word1 >> 5u32) & 0x1fu32;
    let lo12 = ((word1 >> 10u32) & 0xfffu32) as u64;
    link_adrp_page_ok_native(word0, site_addr, target_addr)
        && (is_add && rn == rd && (target_addr & 4095u64) == lo12)
}

pub open(pub) ghost fn link_reloc_adrp_ldr_ref(word0: Nat, word1: Nat, site_addr: Nat, target_addr: Nat) -> bool {
    let rd = word0 & 0x1f;
    let is_ldr = ((word1 >> 24) & 0x3f) == 0x39 && ((word1 >> 22) & 3) == 1;
    let rn = (word1 >> 5) & 0x1f;
    let scale = (word1 >> 30) & 3;
    let imm12 = (word1 >> 10) & 0xfff;
    let scaled_off = if scale == 0 { imm12 } else if scale == 1 { imm12 * 2 } else if scale == 2 { imm12 * 4 } else { imm12 * 8 };
    link_adrp_page_ok_ref(word0, site_addr, target_addr)
        && (is_ldr && rn == rd && scale <= 4 && (target_addr & 4095) == scaled_off)
}

pub fn link_reloc_adrp_ldr_native(word0: u32, word1: u32, site_addr: u64, target_addr: u64) -> (r: bool)
    ensures r == link_reloc_adrp_ldr_ref(word0 as Nat, word1 as Nat, site_addr as Nat, target_addr as Nat)
{
    let rd = word0 & 0x1fu32;
    let is_ldr = ((word1 >> 24u32) & 0x3fu32) == 0x39u32 && ((word1 >> 22u32) & 3u32) == 1u32;
    let rn = (word1 >> 5u32) & 0x1fu32;
    let scale = (word1 >> 30u32) & 3u32;
    let imm12 = ((word1 >> 10u32) & 0xfffu32) as u64;
    let scaled_off = if scale == 0u32 { imm12 } else if scale == 1u32 { imm12 * 2u64 } else if scale == 2u32 { imm12 * 4u64 } else { imm12 * 8u64 };
    link_adrp_page_ok_native(word0, site_addr, target_addr)
        && (is_ldr && rn == rd && scale <= 4u32 && (target_addr & 4095u64) == scaled_off)
}

/// The address an x86-64 `rel32` field names: the next instruction's address plus the displacement
/// sign-extended to 64 bits, modulo 2^64.
pub open(pub) ghost fn x64_rel32_target_ref(site_addr: u64, disp32: u32) -> u64 {
    let sext: u64 = if disp32 < 0x8000_0000 { disp32 as u64 } else { (disp32 as u64) + 0xffff_ffff_0000_0000 };
    site_addr.wrapping_add(4).wrapping_add(sext)
}

pub open(pub) ghost fn link_reloc_x64_abs_ref(
    kind: Nat, word0: u32, site_addr: u64, target_addr: u64, abs64_val: u64, has_fixup: bool, fixup_kind: Nat,
) -> bool {
    if kind == 3 {
        // Accepted sites are in the lower half, and a backward displacement must not wrap below 0.
        site_addr <= 0x7fff_ffff_ffff_ffff
            && (word0 < 0x8000_0000 || (site_addr as Nat) + 4 >= 0x1_0000_0000 - (word0 as Nat))
            && x64_rel32_target_ref(site_addr, word0) == target_addr
    } else if kind == 4 {
        abs64_val == target_addr || (has_fixup && (fixup_kind == 1 || fixup_kind == 2))
    } else {
        false
    }
}

pub fn link_reloc_x64_abs_native(
    kind: u32, word0: u32, site_addr: u64, target_addr: u64, abs64_val: u64, has_fixup: bool, fixup_kind: u32,
) -> (r: bool)
    ensures r == link_reloc_x64_abs_ref(
        kind as Nat, word0, site_addr, target_addr, abs64_val, has_fixup, fixup_kind as Nat,
    )
{
    let d32 = word0 as u64;
    let res: bool = if kind == 3u32 {
        let sext: u64 = if word0 < 0x8000_0000u32 { d32 } else { d32 + 0xffff_ffff_0000_0000u64 };
        site_addr <= 0x7fff_ffff_ffff_ffffu64
            && (word0 < 0x8000_0000u32 || site_addr + 4u64 >= 0x1_0000_0000u64 - d32)
            && site_addr.wrapping_add(4u64).wrapping_add(sext) == target_addr
    } else if kind == 4u32 {
        abs64_val == target_addr || (has_fixup && (fixup_kind == 1u32 || fixup_kind == 2u32))
    } else {
        false
    };
    res
}

pub open(pub) ghost fn link_reloc_adrp_pair_ref(kind: Nat, word0: Nat, word1: Nat, site_addr: Nat, target_addr: Nat) -> bool {
    if kind == 1 {
        link_reloc_adrp_add_ref(word0, word1, site_addr, target_addr)
    } else {
        link_reloc_adrp_ldr_ref(word0, word1, site_addr, target_addr)
    }
}

pub fn link_reloc_adrp_pair_native(kind: u32, word0: u32, word1: u32, site_addr: u64, target_addr: u64) -> (r: bool)
    ensures r == link_reloc_adrp_pair_ref(kind as Nat, word0 as Nat, word1 as Nat, site_addr as Nat, target_addr as Nat)
{
    let res: bool = if kind == 1u32 {
        link_reloc_adrp_add_native(word0, word1, site_addr, target_addr)
    } else {
        link_reloc_adrp_ldr_native(word0, word1, site_addr, target_addr)
    };
    res
}

pub open(pub) ghost fn link_reloc_a64_ref(kind: Nat, word0: Nat, word1: Nat, site_addr: Nat, target_addr: Nat) -> bool {
    if kind == 0 {
        link_reloc_call26_ref(word0, site_addr, target_addr)
    } else {
        link_reloc_adrp_pair_ref(kind, word0, word1, site_addr, target_addr)
    }
}

pub fn link_reloc_a64_native(kind: u32, word0: u32, word1: u32, site_addr: u64, target_addr: u64) -> (r: bool)
    ensures r == link_reloc_a64_ref(kind as Nat, word0 as Nat, word1 as Nat, site_addr as Nat, target_addr as Nat)
{
    let res: bool = if kind == 0u32 {
        link_reloc_call26_native(word0, site_addr, target_addr)
    } else {
        link_reloc_adrp_pair_native(kind, word0, word1, site_addr, target_addr)
    };
    res
}

pub open(pub) ghost fn link_check_reloc_ref(
    kind: Nat,
    word0: u32,
    word1: Nat,
    site_addr: u64,
    target_addr: u64,
    abs64_val: u64,
    has_fixup: bool,
    fixup_kind: Nat,
) -> bool {
    if kind < 3 {
        link_reloc_a64_ref(kind, word0 as Nat, word1, site_addr as Nat, target_addr as Nat)
    } else {
        link_reloc_x64_abs_ref(kind, word0, site_addr, target_addr, abs64_val, has_fixup, fixup_kind)
    }
}

pub fn link_check_reloc_native(
    kind: u32,
    word0: u32,
    word1: u32,
    site_addr: u64,
    target_addr: u64,
    abs64_val: u64,
    has_fixup: bool,
    fixup_kind: u32,
) -> (r: bool)
    ensures r == link_check_reloc_ref(
        kind as Nat, word0, word1 as Nat, site_addr, target_addr,
        abs64_val, has_fixup, fixup_kind as Nat,
    )
{
    let res: bool = if kind < 3u32 {
        link_reloc_a64_native(kind, word0, word1, site_addr, target_addr)
    } else {
        link_reloc_x64_abs_native(kind, word0, site_addr, target_addr, abs64_val, has_fixup, fixup_kind)
    };
    res
}

pub open(pub) ghost fn link_relocs_prefix_ref(
    r_kind: Seq<u32>,
    r_w0: Seq<u32>,
    r_w1: Seq<u32>,
    r_site: Seq<u64>,
    r_tgt: Seq<u64>,
    r_abs64: Seq<u64>,
    r_has_fx: Seq<u8>,
    r_fx_kind: Seq<u32>,
    n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        link_relocs_prefix_ref(r_kind, r_w0, r_w1, r_site, r_tgt, r_abs64, r_has_fx, r_fx_kind, i)
            && link_check_reloc_ref(
                r_kind.index_at(i) as Nat, r_w0.index_at(i), r_w1.index_at(i) as Nat,
                r_site.index_at(i), r_tgt.index_at(i), r_abs64.index_at(i),
                r_has_fx.index_at(i) != 0u8, r_fx_kind.index_at(i) as Nat,
            )
    }
}

pub fn link_relocs_loop_native(
    r_kind: &[u32],
    r_w0: &[u32],
    r_w1: &[u32],
    r_site: &[u64],
    r_tgt: &[u64],
    r_abs64: &[u64],
    r_has_fx: &[u8],
    r_fx_kind: &[u32],
) -> (r: bool)
    requires r_w0.len() == r_kind.len() && r_w1.len() == r_kind.len()
    requires r_site.len() == r_kind.len() && r_tgt.len() == r_kind.len()
    requires r_abs64.len() == r_kind.len() && r_has_fx.len() == r_kind.len() && r_fx_kind.len() == r_kind.len()
    ensures r == link_relocs_prefix_ref(
        r_kind.view(), r_w0.view(), r_w1.view(), r_site.view(), r_tgt.view(),
        r_abs64.view(), r_has_fx.view(), r_fx_kind.view(), r_kind.view().len(),
    )
{
    let n = r_kind.len();
    let mut i: usize = 0usize;
    let mut ok: bool = true;
    while i < n
        invariant (i as Nat) <= r_kind.view().len()
        invariant ok == link_relocs_prefix_ref(
            r_kind.view(), r_w0.view(), r_w1.view(), r_site.view(), r_tgt.view(),
            r_abs64.view(), r_has_fx.view(), r_fx_kind.view(), i as Nat,
        )
        decreases n - i
    {
        ok = ok && link_check_reloc_native(
            r_kind[i], r_w0[i], r_w1[i], r_site[i], r_tgt[i], r_abs64[i],
            r_has_fx[i] != 0u8, r_fx_kind[i],
        );
        i += 1usize;
    }
    ok
}

pub open(pub) ghost fn link_relocs_check_ref(
    r_kind: Seq<u32>,
    r_w0: Seq<u32>,
    r_w1: Seq<u32>,
    r_site: Seq<u64>,
    r_tgt: Seq<u64>,
    r_abs64: Seq<u64>,
    r_has_fx: Seq<u8>,
    r_fx_kind: Seq<u32>,
) -> bool {
    if ((r_w0.len() == r_kind.len() && r_w1.len() == r_kind.len())
        && (r_site.len() == r_kind.len() && r_tgt.len() == r_kind.len()))
        && (r_abs64.len() == r_kind.len() && r_has_fx.len() == r_kind.len() && r_fx_kind.len() == r_kind.len())
    {
        link_relocs_prefix_ref(r_kind, r_w0, r_w1, r_site, r_tgt, r_abs64, r_has_fx, r_fx_kind, r_kind.len())
    } else {
        false
    }
}

pub fn link_relocs_check_native(
    r_kind: &[u32],
    r_w0: &[u32],
    r_w1: &[u32],
    r_site: &[u64],
    r_tgt: &[u64],
    r_abs64: &[u64],
    r_has_fx: &[u8],
    r_fx_kind: &[u32],
) -> (r: bool)
    ensures r == link_relocs_check_ref(
        r_kind.view(), r_w0.view(), r_w1.view(), r_site.view(), r_tgt.view(),
        r_abs64.view(), r_has_fx.view(), r_fx_kind.view(),
    )
{
    let n = r_kind.len();
    if ((r_w0.len() == n && r_w1.len() == n) && (r_site.len() == n && r_tgt.len() == n))
        && (r_abs64.len() == n && r_has_fx.len() == n && r_fx_kind.len() == n)
    {
        link_relocs_loop_native(r_kind, r_w0, r_w1, r_site, r_tgt, r_abs64, r_has_fx, r_fx_kind)
    } else {
        false
    }
}

pub open(pub) ghost fn link_check_ref(
    seg_vaddr: Seq<u64>,
    seg_filesz: Seq<u64>,
    seg_memsz: Seq<u64>,
    is_static_exec: bool,
    fixup_count: Nat,
    fun_ids: Seq<u64>,
    r_kind: Seq<u32>,
    r_w0: Seq<u32>,
    r_w1: Seq<u32>,
    r_site: Seq<u64>,
    r_tgt: Seq<u64>,
    r_abs64: Seq<u64>,
    r_has_fx: Seq<u8>,
    r_fx_kind: Seq<u32>,
) -> bool {
    let segs_ok = if seg_filesz.len() == seg_vaddr.len() && seg_memsz.len() == seg_vaddr.len() {
        wf_segs_prefix_ref(seg_vaddr, seg_filesz, seg_memsz, seg_vaddr.len())
    } else { false };
    let static_ok = !is_static_exec || fixup_count == 0;
    let fids_ok = wf_funids_unique_prefix_ref(fun_ids, fun_ids.len());
    let rels_ok = link_relocs_check_ref(r_kind, r_w0, r_w1, r_site, r_tgt, r_abs64, r_has_fx, r_fx_kind);
    (segs_ok && static_ok) && (fids_ok && rels_ok)
}

pub fn accel_link_check_core(
    seg_vaddr: &[u64],
    seg_filesz: &[u64],
    seg_memsz: &[u64],
    is_static_exec: bool,
    fixup_count: usize,
    fun_ids: &[u64],
    r_kind: &[u32],
    r_w0: &[u32],
    r_w1: &[u32],
    r_site: &[u64],
    r_tgt: &[u64],
    r_abs64: &[u64],
    r_has_fx: &[u8],
    r_fx_kind: &[u32],
) -> (r: bool)
    ensures r == link_check_ref(
        seg_vaddr.view(), seg_filesz.view(), seg_memsz.view(),
        is_static_exec, fixup_count as Nat, fun_ids.view(),
        r_kind.view(), r_w0.view(), r_w1.view(), r_site.view(), r_tgt.view(),
        r_abs64.view(), r_has_fx.view(), r_fx_kind.view(),
    )
{
    let segs_ok = wf_segs_native(seg_vaddr, seg_filesz, seg_memsz);
    let static_ok = !is_static_exec || fixup_count == 0usize;
    let fids_ok = wf_funids_unique_native(fun_ids);
    let rels_ok = link_relocs_check_native(r_kind, r_w0, r_w1, r_site, r_tgt, r_abs64, r_has_fx, r_fx_kind);
    (segs_ok && static_ok) && (fids_ok && rels_ok)
}

pub law link_check_equiv(
    seg_vaddr: &[u64],
    seg_filesz: &[u64],
    seg_memsz: &[u64],
    is_static_exec: bool,
    fixup_count: usize,
    fun_ids: &[u64],
    r_kind: &[u32],
    r_w0: &[u32],
    r_w1: &[u32],
    r_site: &[u64],
    r_tgt: &[u64],
    r_abs64: &[u64],
    r_has_fx: &[u8],
    r_fx_kind: &[u32],
)
    ensures accel_link_check_core(
        seg_vaddr, seg_filesz, seg_memsz, is_static_exec, fixup_count, fun_ids,
        r_kind, r_w0, r_w1, r_site, r_tgt, r_abs64, r_has_fx, r_fx_kind,
    ) == link_check_ref(
        seg_vaddr.view(), seg_filesz.view(), seg_memsz.view(),
        is_static_exec, fixup_count as Nat, fun_ids.view(),
        r_kind.view(), r_w0.view(), r_w1.view(), r_site.view(), r_tgt.view(),
        r_abs64.view(), r_has_fx.view(), r_fx_kind.view(),
    )
    by crush;

// ---- Pairing 9c: Whole-Image `accel_data_check_core` <-> `data_check_ref` -----------------------

pub open(pub) ghost fn is_pow2_u64_ref(x: Nat) -> bool {
    if x > 0 && x <= 0x4000_0000 {
        bv_bitwise64_ref(5, x, x - 1) == 0
    } else {
        false
    }
}

pub fn is_pow2_u64_native(x: u64) -> (r: bool)
    ensures r == is_pow2_u64_ref(x as Nat)
{
    if x > 0u64 && x <= 0x4000_0000u64 {
        bv_bitwise64_native(5u32, x, x - 1u64) == 0u64
    } else {
        false
    }
}

pub open(pub) ghost fn wf_layout_fields_prefix_ref(
    size: Nat,
    align: Nat,
    field_offs: Seq<u64>,
    field_sizes: Seq<u64>,
    field_aligns: Seq<u64>,
    n: Nat,
) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        let fo = field_offs.index_at(i) as Nat;
        let fs = field_sizes.index_at(i) as Nat;
        let fa = field_aligns.index_at(i) as Nat;
        let fa_ok = is_pow2_u64_ref(fa) && fa <= align && (if fa > 0 { (fo % fa) == 0 } else { false });
        let fit_ok = fo <= size && fs <= size - fo;
        let order_ok = if i == 0 {
            true
        } else {
            let po = field_offs.index_at(i - 1) as Nat;
            let ps = field_sizes.index_at(i - 1) as Nat;
            po <= fo && ps <= fo - po
        };
        wf_layout_fields_prefix_ref(size, align, field_offs, field_sizes, field_aligns, i)
            && (fa_ok && fit_ok && order_ok)
    }
}

pub fn wf_layout_fields_native(
    size: u64,
    align: u64,
    field_offs: &[u64],
    field_sizes: &[u64],
    field_aligns: &[u64],
) -> (r: bool)
    ensures r == (if field_sizes.view().len() == field_offs.view().len() && field_aligns.view().len() == field_offs.view().len() {
        wf_layout_fields_prefix_ref(size as Nat, align as Nat, field_offs.view(), field_sizes.view(), field_aligns.view(), field_offs.view().len())
    } else { false })
{
    let n = field_offs.len();
    if field_sizes.len() == n && field_aligns.len() == n {
        let mut i: usize = 0usize;
        let mut ok: bool = true;
        while i < n
            invariant (i as Nat) <= field_offs.view().len()
            invariant ok == wf_layout_fields_prefix_ref(size as Nat, align as Nat, field_offs.view(), field_sizes.view(), field_aligns.view(), i as Nat)
            decreases n - i
        {
            let fo = field_offs[i];
            let fs = field_sizes[i];
            let fa = field_aligns[i];
            let fa_ok = is_pow2_u64_native(fa) && fa <= align && (if fa > 0u64 { (fo % fa) == 0u64 } else { false });
            let fit_ok = fo <= size && fs <= size - fo;
            let order_ok = if i == 0usize {
                true
            } else {
                let po = field_offs[i - 1usize];
                let ps = field_sizes[i - 1usize];
                po <= fo && ps <= fo - po
            };
            ok = ok && (fa_ok && fit_ok && order_ok);
            i += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn wf_layout_head_ref(
    size: Nat, align: Nat, has_niche: bool, niche_off: Nat, niche_size: Nat,
) -> bool {
    let align_ok = is_pow2_u64_ref(align) && (if align > 0 { (size % align) == 0 } else { false });
    let niche_ok = !has_niche || (niche_size > 0 && niche_off <= size && niche_size <= size - niche_off);
    size <= 0x7fff_ffff_ffff_ffff && align_ok && niche_ok
}

pub fn wf_layout_head_native(
    size: u64, align: u64, has_niche: bool, niche_off: u64, niche_size: u64,
) -> (r: bool)
    ensures r == wf_layout_head_ref(size as Nat, align as Nat, has_niche, niche_off as Nat, niche_size as Nat)
{
    let align_ok = is_pow2_u64_native(align) && (if align > 0u64 { (size % align) == 0u64 } else { false });
    let niche_ok = !has_niche || (niche_size > 0u64 && niche_off <= size && niche_size <= size - niche_off);
    size <= 0x7fff_ffff_ffff_ffffu64 && align_ok && niche_ok
}

pub open(pub) ghost fn data_ro_segment_ok_ref(
    seg_vaddr: Nat, seg_memsz: Nat, seg_is_ro: bool, data_vaddr: Nat, data_len: Nat,
) -> bool {
    seg_is_ro
        && seg_vaddr <= 0x7fff_ffff_ffff_ffff
        && seg_memsz <= 0x7fff_ffff_ffff_ffff
        && data_vaddr >= seg_vaddr
        && data_len <= seg_memsz
        && (data_vaddr - seg_vaddr) <= seg_memsz - data_len
}

pub fn data_ro_segment_ok_native(
    seg_vaddr: u64, seg_memsz: u64, seg_is_ro: bool, data_vaddr: u64, data_len: u64,
) -> (r: bool)
    ensures r == data_ro_segment_ok_ref(
        seg_vaddr as Nat, seg_memsz as Nat, seg_is_ro, data_vaddr as Nat, data_len as Nat,
    )
{
    seg_is_ro
        && seg_vaddr <= 0x7fff_ffff_ffff_ffffu64
        && seg_memsz <= 0x7fff_ffff_ffff_ffffu64
        && data_vaddr >= seg_vaddr
        && data_len <= seg_memsz
        && (data_vaddr - seg_vaddr) <= seg_memsz - data_len
}

pub open(pub) ghost fn data_bytes_prefix_ref(exp_bytes: Seq<u8>, act_bytes: Seq<u8>, n: Nat) -> bool
    decreases n
{
    if n == 0 {
        true
    } else {
        let i = n - 1;
        data_bytes_prefix_ref(exp_bytes, act_bytes, i) && (exp_bytes.index_at(i) == act_bytes.index_at(i))
    }
}

pub fn data_bytes_eq_native(exp_bytes: &[u8], act_bytes: &[u8]) -> (r: bool)
    ensures r == (if act_bytes.view().len() == exp_bytes.view().len() {
        data_bytes_prefix_ref(exp_bytes.view(), act_bytes.view(), exp_bytes.view().len())
    } else { false })
{
    let n = exp_bytes.len();
    if act_bytes.len() == n {
        let mut i: usize = 0usize;
        let mut ok: bool = true;
        while i < n
            invariant (i as Nat) <= exp_bytes.view().len()
            invariant ok == data_bytes_prefix_ref(exp_bytes.view(), act_bytes.view(), i as Nat)
            decreases n - i
        {
            ok = ok && (exp_bytes[i] == act_bytes[i]);
            i += 1usize;
        }
        ok
    } else {
        false
    }
}

pub open(pub) ghost fn data_check_ref(
    size: Nat,
    align: Nat,
    field_offs: Seq<u64>,
    field_sizes: Seq<u64>,
    field_aligns: Seq<u64>,
    has_niche: bool,
    niche_off: Nat,
    niche_size: Nat,
    seg_vaddr: Nat,
    seg_memsz: Nat,
    seg_is_ro: bool,
    data_vaddr: Nat,
    exp_bytes: Seq<u8>,
    act_bytes: Seq<u8>,
) -> bool {
    let head_ok = wf_layout_head_ref(size, align, has_niche, niche_off, niche_size);
    let fields_ok = if field_sizes.len() == field_offs.len() && field_aligns.len() == field_offs.len() {
        wf_layout_fields_prefix_ref(size, align, field_offs, field_sizes, field_aligns, field_offs.len())
    } else { false };
    let ro_ok = data_ro_segment_ok_ref(seg_vaddr, seg_memsz, seg_is_ro, data_vaddr, exp_bytes.len());
    let bytes_ok = if act_bytes.len() == exp_bytes.len() {
        data_bytes_prefix_ref(exp_bytes, act_bytes, exp_bytes.len())
    } else { false };
    (head_ok && fields_ok) && (ro_ok && bytes_ok)
}

pub fn accel_data_check_core(
    size: u64,
    align: u64,
    field_offs: &[u64],
    field_sizes: &[u64],
    field_aligns: &[u64],
    has_niche: bool,
    niche_off: u64,
    niche_size: u64,
    seg_vaddr: u64,
    seg_memsz: u64,
    seg_is_ro: bool,
    data_vaddr: u64,
    exp_bytes: &[u8],
    act_bytes: &[u8],
) -> (r: bool)
    ensures r == data_check_ref(
        size as Nat, align as Nat, field_offs.view(), field_sizes.view(), field_aligns.view(),
        has_niche, niche_off as Nat, niche_size as Nat,
        seg_vaddr as Nat, seg_memsz as Nat, seg_is_ro, data_vaddr as Nat,
        exp_bytes.view(), act_bytes.view(),
    )
{
    let head_ok = wf_layout_head_native(size, align, has_niche, niche_off, niche_size);
    let fields_ok = wf_layout_fields_native(size, align, field_offs, field_sizes, field_aligns);
    let ro_ok = data_ro_segment_ok_native(seg_vaddr, seg_memsz, seg_is_ro, data_vaddr, exp_bytes.len() as u64);
    let bytes_ok = data_bytes_eq_native(exp_bytes, act_bytes);
    (head_ok && fields_ok) && (ro_ok && bytes_ok)
}

pub law data_check_equiv(
    size: u64,
    align: u64,
    field_offs: &[u64],
    field_sizes: &[u64],
    field_aligns: &[u64],
    has_niche: bool,
    niche_off: u64,
    niche_size: u64,
    seg_vaddr: u64,
    seg_memsz: u64,
    seg_is_ro: bool,
    data_vaddr: u64,
    exp_bytes: &[u8],
    act_bytes: &[u8],
)
    ensures accel_data_check_core(
        size, align, field_offs, field_sizes, field_aligns,
        has_niche, niche_off, niche_size,
        seg_vaddr, seg_memsz, seg_is_ro, data_vaddr, exp_bytes, act_bytes,
    ) == data_check_ref(
        size as Nat, align as Nat, field_offs.view(), field_sizes.view(), field_aligns.view(),
        has_niche, niche_off as Nat, niche_size as Nat,
        seg_vaddr as Nat, seg_memsz as Nat, seg_is_ro, data_vaddr as Nat,
        exp_bytes.view(), act_bytes.view(),
    )
    by crush;
