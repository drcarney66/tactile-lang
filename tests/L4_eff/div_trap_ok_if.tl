//! L4_eff: `div` + `trap` effects, `ok_if` no-trap discharge clauses, and `returns` partiality
//! specifications.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::ghost_num::Int;
use lang::int::{u8, u16, u32, u64, usize};
use lang::trap::{TrapKind, trap};

/// Returns `true` iff ASCII byte `b` is a decimal digit `'0'..='9'`.
pub open(pub) fn is_ascii_digit_byte(b: u8) -> (ok: bool)
    ensures ok <==> (b'0' <= b && b <= b'9')
{
    b'0' <= b && b <= b'9'
}

/// Collatz step counter with no termination measure (`div`) and checked arithmetic (`trap`).
pub fn collatz_steps(n: u64) -> u64 with div + trap {
    let mut steps: u64 = 0u64;
    let mut x: u64 = n;
    while x > 1u64 {
        x = if (x % 2u64) == 0u64 { x / 2u64 } else { 3u64 * x + 1u64 };
        steps += 1u64;
    }
    steps
}

/// Laws reach `div` functions through `returns` and explicit `[f::body]` hints.
pub law collatz_27()
    ensures collatz_steps(27u64) returns 111u64
    by eval([collatz_steps::body]);

/// Parses an ASCII decimal digit slice into `u32`, trapping on any non-digit or `u32` overflow,
/// with `ok_if valid` discharging all traps for 0..=9 valid ASCII digits.
pub open fn parse_u32(s: &[u8]) -> (r: u32) with trap
    ok_if valid: s.len() <= 9usize && forall i in 0usize..s.len() { is_ascii_digit_byte(s[i]) }
{
    let mut acc: u32 = 0u32;
    for &b in s {
        if !is_ascii_digit_byte(b) {
            trap(TrapKind::Abort(1u16));
        }
        acc = acc * 10u32 + ((b - b'0') as u32);
    }
    acc
}

/// Calling `parse_u32` inside a pure law is discharged by `parse_u32::ok_if`.
pub law parse_digit(c: u8)
    requires is_ascii_digit_byte(c)
    ensures (parse_u32([c].as_slice()) as Int) == (c as Int) - (b'0' as Int)
    by crush([parse_u32, is_ascii_digit_byte]);

/// Every returning execution of `parse_u32(s)` implies every byte of `s` is an ASCII digit
/// (`forall r: _` infers `u32` from `parse_u32(s)`).
pub law parse_digits_only(s: &[u8])
    ensures forall r: _ {
        parse_u32(s) returns r ==> forall i in 0usize..s.len() { is_ascii_digit_byte(s[i]) }
    }
    by crush([parse_u32, is_ascii_digit_byte]);

/// Pure caller (empty row: zero `trap`!) where `parse_u32::ok_if` discharges the trap obligation
/// (`trap` stops at the first caller that proves its calls).
pub fn parse_four_digits(d0: u8, d1: u8, d2: u8, d3: u8) -> (r: u32)
    requires is_ascii_digit_byte(d0)
        && is_ascii_digit_byte(d1)
        && is_ascii_digit_byte(d2)
        && is_ascii_digit_byte(d3)
    ensures r <= 9999u32
{
    let buf: [u8; 4usize] = [d0, d1, d2, d3];
    assert ok: buf.len() <= 9usize && forall i in 0usize..buf.len() { is_ascii_digit_byte(buf[i]) }
        by crush([is_ascii_digit_byte]);
    parse_u32(buf.as_slice())
}

/// Verifies `parse_four_digits` on `"2026"` with zero traps and empty effect row.
pub fn main() -> u8 {
    let year = parse_four_digits(b'2', b'0', b'2', b'6');
    if year == 2026u32 {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body, parse_four_digits::body]);
