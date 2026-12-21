//! x86_64 execution test: `-` before the magnitude of a signed type's `MIN` is `MIN`, wherever it
//! is written, and reads as a canonical value of that width. `main` returns the number of the first
//! failing check, or 0.
//! expect: 0
use lang::int::{u8, u64, i8, i16, i32, i64, isize};

const M8: i8 = -128i8;
const M64: i64 = -9223372036854775808i64;

struct S { v: i16 }

fn m8() -> i8 { -128i8 }
fn m16() -> i16 { -32768i16 }
fn m32() -> i32 { -2147483648i32 }
fn m64() -> i64 { -9223372036854775808i64 }
fn msz() -> isize { -9223372036854775808isize }
fn inferred() -> i8 { -128 }
fn pick(c: bool, x: i8) -> i8 { if c { -128i8 } else { x } }

pub fn main() -> u8 {
    if m8() != -127i8 - 1i8 || m16() != -32767i16 - 1i16 { return 1u8; }
    if m32() != -2147483647i32 - 1i32 || m64() != -9223372036854775807i64 - 1i64 { return 2u8; }
    if i64::narrow(m8()) != (-128i64) || i64::narrow(m16()) != (-32768i64) { return 3u8; }
    if i64::narrow(m32()) != (-2147483648i64) || msz() + 1isize != (-9223372036854775807isize) { return 4u8; }
    if M8 != m8() || M64 != m64() || inferred() != m8() { return 5u8; }
    let s = S { v: -32768i16 };
    if s.v != m16() || s.v >= 0i16 { return 6u8; }
    let a = [-128i8, 127i8];
    if a[0usize] != m8() || a[0usize] >= a[1usize] { return 7u8; }
    let t = (-2147483648i32, 0u8);
    if t.0 != m32() { return 8u8; }
    let x: i8 = -128;
    if x != -128 || x != -128i8 { return 9u8; }
    if pick(true, 0i8) != x || pick(false, 5i8) != 5i8 { return 10u8; }
    if x.wrapping_neg() != x || x.wrapping_sub(1i8) != 127i8 { return 11u8; }
    if x.wrapping_div(-1i8) != x || x.wrapping_rem(-1i8) != 0i8 { return 12u8; }
    if i64::truncate(x) != (-128i64) || u64::truncate(x) != 18446744073709551488u64 { return 13u8; }
    if x + 127i8 != -1i8 || x / 2i8 != -64i8 { return 14u8; }
    0u8
}
