//! Partial functions in laws: `div`, `trap`, `ok_if`, `returns`, and explicitly body-dependent
//! evaluation (`examples/collatz.tl`).
//!
//! Demonstrates:
//! - A `with div + trap` function (`collatz_steps`) whose concrete termination on `27` is proved
//!   via `collatz_steps(27u64) returns 111u64 by eval([collatz_steps::body])`;
//! - A `with trap` function (`parse_u32`) carrying a named `ok_if valid:` non-trapping contract;
//! - Direct call of a `trap` function inside a law (`parse_digit`), where `ok_if` discharges the
//!   non-trap obligation;
//! - Universal partial-correctness specification (`parse_digits_only`) using `forall r: _` and
//!   the non-binding relation `parse_u32(s) returns r ==> ..`.

use lang::ghost_num::Int;
use lang::int::{u8, u16, u32, u64, usize};
use lang::trap::{TrapKind, trap};
use std::char::char;

/// Counts Collatz iterations from `n` down to `<= 1`.
///
/// Carries `div` (no termination measure) and `trap` (`3 * x + 1` or `steps += 1` may overflow).
pub fn collatz_steps(n: u64) -> u64 with div + trap {
    let mut steps: u64 = 0u64;
    let mut x = n;
    while x > 1u64 {
        x = if x % 2u64 == 0u64 {
            x / 2u64
        } else {
            3u64 * x + 1u64
        };
        steps += 1u64;
    }
    steps
}

/// Concrete evaluation of closed `collatz_steps` on `27`, explicitly citing `collatz_steps::body`.
pub law collatz_27()
    ensures collatz_steps(27u64) returns 111u64
    by eval([collatz_steps::body]);

/// Concrete evaluation on `1` completes in zero steps.
pub law collatz_1()
    ensures collatz_steps(1u64) returns 0u64
    by eval([collatz_steps::body]);

/// Parses an ASCII decimal byte slice into a `u32`.
///
/// Traps on a non-digit byte (`TrapKind::Abort(1u16)`) or when the accumulated decimal value
/// overflows `u32`. Guaranteed not to trap whenever `valid` holds (`<= 9` ASCII digits).
pub open fn parse_u32(s: &[u8]) -> (r: u32) with trap
    ok_if valid: s.len() <= 9 && forall i in 0usize..s.len() { (s[i] as char).is_ascii_digit() }
{
    let mut acc: u32 = 0u32;
    for &b in s {
        if !(b as char).is_ascii_digit() {
            trap(TrapKind::Abort(1u16));
        }
        acc = acc * 10u32 + (b - b'0') as u32;
    }
    acc
}

/// In `parse_u32`'s defining module, a single ASCII digit meets `ok_if valid:` and evaluates
/// directly to its numeric value `c - b'0'`.
law parse_digit(c: u8)
    requires (c as char).is_ascii_digit()
    ensures (parse_u32(&[c]) as Int) == c - b'0'
    by crush([parse_u32, char::is_ascii_digit]);

/// Whenever `parse_u32(s)` returns normally without trapping, every input byte was an ASCII digit.
law parse_digits_only(s: &[u8])
    ensures forall r: _ {
        parse_u32(s) returns r ==> forall i in 0usize..s.len() { (s[i] as char).is_ascii_digit() }
    }
    by crush([parse_u32]);

/// Runs both `collatz_steps(27u64)` and `parse_u32(b"111")` and confirms they agree.
pub fn main() -> u8 with div + trap {
    let steps = collatz_steps(27u64);
    let expected = parse_u32(b"111");
    if steps == (expected as u64) {
        0u8
    } else {
        1u8
    }
}

/// Confirms `main()` terminates with `0u8`.
pub law main_returns_zero()
    ensures main() returns 0u8
    by eval([main::body, collatz_steps::body, parse_u32::body]);
