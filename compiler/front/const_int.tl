//! Integer constant arithmetic as the x86_64 code computes it (`compiler/front/const_int.tl`):
//! two's complement at the operand width. A value is its pattern extended to 64 bits by its
//! signedness, and an operation is `None` where the compiled one traps.

use crate::parse::BinOp;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::int::{i64, u32, u64};
use lang::option::Option;
use lang::str::str;

/// The low `w` bits of `v`, extended by `signed`.
pub fn int_canon(v: u64, w: u32, signed: bool) -> u64 {
    if w == 0u32 || w >= 64u32 {
        return v;
    }
    let mask = (1u64 << w) - 1u64;
    let low = v & mask;
    if signed && (low >> (w - 1u32)) != 0u64 { low | (mask ^ u64::MAX) } else { low }
}

fn int_is_neg(v: u64, signed: bool) -> bool {
    signed && (v >> 63u32) != 0u64
}

fn int_magnitude(v: u64, signed: bool) -> u64 {
    if int_is_neg(v, signed) { 0u64.wrapping_sub(v) } else { v }
}

/// Whether the value with pattern `v`, signed or not per `from`, is a value of the `w`-bit type.
pub fn int_fits(v: u64, from: bool, w: u32, signed: bool) -> bool {
    if int_is_neg(v, from) {
        signed && int_canon(v, w, true) == v
    } else {
        int_canon(v, w, signed) == v && !int_is_neg(v, signed)
    }
}

/// `r`, the exact result of an operation on operands narrower than 64 bits, if it is a `w`-bit value.
fn int_narrow_result(r: u64, w: u32, signed: bool) -> Option<u64> {
    if int_canon(r, w, signed) == r { Option::Some(r) } else { Option::None }
}

fn int_add(a: u64, b: u64, w: u32, signed: bool) -> Option<u64> {
    let r = a.wrapping_add(b);
    if w < 64u32 {
        return int_narrow_result(r, w, signed);
    }
    let over = if signed { (((a ^ r) & (b ^ r)) >> 63u32) != 0u64 } else { r < a };
    if over { Option::None } else { Option::Some(r) }
}

fn int_sub(a: u64, b: u64, w: u32, signed: bool) -> Option<u64> {
    let r = a.wrapping_sub(b);
    if w < 64u32 {
        return int_narrow_result(r, w, signed);
    }
    let over = if signed { (((a ^ b) & (a ^ r)) >> 63u32) != 0u64 } else { a < b };
    if over { Option::None } else { Option::Some(r) }
}

fn int_mul(a: u64, b: u64, w: u32, signed: bool) -> Option<u64> {
    if w < 64u32 {
        // Two operands of at most 32 bits have a product that fits 64.
        return int_narrow_result(a.wrapping_mul(b), w, signed);
    }
    let neg = int_is_neg(a, signed) != int_is_neg(b, signed);
    let ma = int_magnitude(a, signed);
    let mb = int_magnitude(b, signed);
    if mb != 0u64 && ma > u64::MAX / mb {
        return Option::None;
    }
    let p = ma * mb;
    if signed {
        let limit = if neg { 0x8000_0000_0000_0000u64 } else { 0x7FFF_FFFF_FFFF_FFFFu64 };
        if p > limit {
            return Option::None;
        }
    }
    Option::Some(if neg { 0u64.wrapping_sub(p) } else { p })
}

/// Truncating division and remainder, which trap on a zero divisor and on `MIN / -1`.
fn int_div_rem(a: u64, b: u64, w: u32, signed: bool, rem: bool) -> Option<u64> {
    if b == 0u64 {
        return Option::None;
    }
    if signed && b == u64::MAX && a == int_canon(1u64 << (w - 1u32), w, true) {
        return Option::None;
    }
    let ma = int_magnitude(a, signed);
    let mb = int_magnitude(b, signed);
    if mb == 0u64 {
        return Option::None;
    }
    let q = if rem { ma % mb } else { ma / mb };
    let neg = if rem {
        int_is_neg(a, signed)
    } else {
        int_is_neg(a, signed) != int_is_neg(b, signed)
    };
    Option::Some(if neg { 0u64.wrapping_sub(q) } else { q })
}

fn int_shr_bits(a: u64, amt: u32, signed: bool) -> u64
    requires amt < 64u32
{
    if signed { (a.cast_signed() >> amt).cast_unsigned() } else { a >> amt }
}

fn int_lt(a: u64, b: u64, signed: bool) -> bool {
    if signed { a.cast_signed() < b.cast_signed() } else { a < b }
}

fn int_bool(b: bool) -> Option<u64> {
    Option::Some(if b { 1u64 } else { 0u64 })
}

/// `a op b` on `w`-bit operands (`w` is 8, 16, 32 or 64). A comparison gives 0 or 1, and a shift's
/// `b` is its amount. `None` is a trap, or an operator that is not integer arithmetic.
pub fn int_binop(op: BinOp, a: u64, b: u64, w: u32, signed: bool) -> Option<u64> {
    if w == 0u32 || w > 64u32 {
        return Option::None;
    }
    match op {
        BinOp::Add => int_add(a, b, w, signed),
        BinOp::Sub => int_sub(a, b, w, signed),
        BinOp::Mul => int_mul(a, b, w, signed),
        BinOp::Div => int_div_rem(a, b, w, signed, false),
        BinOp::Rem => int_div_rem(a, b, w, signed, true),
        BinOp::BitAnd => Option::Some(a & b),
        BinOp::BitOr => Option::Some(a | b),
        BinOp::BitXor => Option::Some(a ^ b),
        BinOp::Shl => if b < (w as u64) {
            Option::Some(int_canon(a << u32::truncate(b), w, signed))
        } else {
            Option::None
        },
        BinOp::Shr => if b < (w as u64) {
            Option::Some(int_shr_bits(a, u32::truncate(b), signed))
        } else {
            Option::None
        },
        BinOp::Eq => int_bool(a == b),
        BinOp::Ne => int_bool(a != b),
        BinOp::Lt => int_bool(int_lt(a, b, signed)),
        BinOp::Le => int_bool(!int_lt(b, a, signed)),
        BinOp::Gt => int_bool(int_lt(b, a, signed)),
        BinOp::Ge => int_bool(!int_lt(a, b, signed)),
        _ => Option::None,
    }
}

/// `-a`, which traps on a signed `MIN` and on a nonzero unsigned value.
pub fn int_neg(a: u64, w: u32, signed: bool) -> Option<u64> {
    int_binop(BinOp::Sub, 0u64, a, w, signed)
}

/// `!a`, the complement at width `w`.
pub fn int_not(a: u64, w: u32, signed: bool) -> u64 {
    int_canon(a ^ u64::MAX, w, signed)
}

/// `a.saturating_*(b)`: the exact result, or the bound of the type that it passes.
fn int_saturating(name: &str, a: u64, b: u64, w: u32, signed: bool) -> u64 {
    let op = if name == "saturating_add" { BinOp::Add } else if name == "saturating_sub" { BinOp::Sub } else { BinOp::Mul };
    if let Option::Some(r) = int_binop(op, a, b, w, signed) {
        return r;
    }
    if !signed {
        return if name == "saturating_sub" { 0u64 } else { int_canon(u64::MAX, w, false) };
    }
    // A signed sum or difference overflows on the side of `a`, a product on that of its sign.
    let down = if name == "saturating_mul" { int_is_neg(a, true) != int_is_neg(b, true) } else { int_is_neg(a, true) };
    let top = 1u64 << (w - 1u32);
    if down { int_canon(top, w, true) } else { top - 1u64 }
}

/// Whether `name` is an integer method `int_method` computes that takes one argument.
pub fn int_method_takes_arg(name: &str) -> Option<bool> {
    if name == "wrapping_add" || name == "wrapping_sub" || name == "wrapping_mul" || name == "wrapping_div"
        || name == "wrapping_rem" || name == "wrapping_shl" || name == "wrapping_shr"
        || name == "saturating_add" || name == "saturating_sub" || name == "saturating_mul"
    {
        Option::Some(true)
    } else if name == "wrapping_neg" || name == "cast_signed" || name == "cast_unsigned" {
        Option::Some(false)
    } else {
        Option::None
    }
}

/// `a.name(b)` for a wrapping or saturating operation or a same-width sign cast on a `w`-bit
/// receiver: the result and its signedness. `None` is a trap, or another name.
pub fn int_method(name: &str, a: u64, b: u64, w: u32, signed: bool) -> Option<(u64, bool)> {
    if w == 0u32 || w > 64u32 {
        return Option::None;
    }
    if name == "cast_signed" {
        return Option::Some((int_canon(a, w, true), true));
    }
    if name == "cast_unsigned" {
        return Option::Some((int_canon(a, w, false), false));
    }
    if name == "saturating_add" || name == "saturating_sub" || name == "saturating_mul" {
        return Option::Some((int_saturating(name, a, b, w, signed), signed));
    }
    let r = if name == "wrapping_add" {
        int_canon(a.wrapping_add(b), w, signed)
    } else if name == "wrapping_sub" {
        int_canon(a.wrapping_sub(b), w, signed)
    } else if name == "wrapping_mul" {
        int_canon(a.wrapping_mul(b), w, signed)
    } else if name == "wrapping_neg" {
        int_canon(0u64.wrapping_sub(a), w, signed)
    } else if name == "wrapping_shl" {
        int_canon(a << u32::truncate(b & ((w - 1u32) as u64)), w, signed)
    } else if name == "wrapping_shr" {
        int_shr_bits(a, u32::truncate(b & ((w - 1u32) as u64)), signed)
    } else if name == "wrapping_div" || name == "wrapping_rem" {
        if b == 0u64 {
            return Option::None;
        }
        if signed && b == u64::MAX && a == int_canon(1u64 << (w - 1u32), w, true) {
            if name == "wrapping_div" { a } else { 0u64 }
        } else {
            match int_div_rem(a, b, w, signed, name == "wrapping_rem") {
                Option::Some(q) => q,
                Option::None => return Option::None,
            }
        }
    } else {
        return Option::None;
    };
    Option::Some((r, signed))
}
