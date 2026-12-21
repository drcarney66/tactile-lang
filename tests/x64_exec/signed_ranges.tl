//! x86_64 execution test: `for` over a signed range visits the values in signed order, up to and
//! including the type's maximum. `main` returns the number of the first failing check, or 0.
//! expect: 0
use lang::int::{u8, u32, i8, i16, i32, i64, isize};

/// Iterations and sum of `lo..hi` and `lo..=hi`, folded into one value.
fn walk8(lo: i8, hi: i8, incl: bool) -> i64 {
    let mut n = 0i64;
    let mut s = 0i64;
    if incl {
        for i in lo..=hi { n += 1i64; s += i64::narrow(i); }
    } else {
        for i in lo..hi { n += 1i64; s += i64::narrow(i); }
    }
    n * 100000i64 + s
}

fn last16(lo: i16) -> i16 { let mut l = 0i16; for i in lo..=32767i16 { l = i; } l }

fn count32(lo: i32, hi: i32) -> u32 { let mut n = 0u32; for _ in lo..hi { n += 1u32; } n }

pub fn main() -> u8 {
    if walk8(-3i8, 2i8, false) != 499995i64 || walk8(-3i8, 2i8, true) != 599997i64 { return 1u8; }
    if walk8(2i8, -3i8, false) != 0i64 || walk8(2i8, -3i8, true) != 0i64 { return 2u8; }
    if walk8(-5i8, -5i8, false) != 0i64 || walk8(-5i8, -5i8, true) != 99995i64 { return 3u8; }
    let min8 = -127i8 - 1i8;
    if walk8(min8, 127i8, true) != 25599872i64 || walk8(min8, 127i8, false) != 25499745i64 { return 4u8; }
    if walk8(125i8, 127i8, true) != 300378i64 || walk8(min8, min8, true) != 99872i64 { return 5u8; }
    if last16(32760i16) != 32767i16 || last16(-32767i16 - 1i16) != 32767i16 { return 6u8; }
    if count32(-2147483647i32 - 1i32, -2147483645i32) != 3u32 { return 7u8; }
    if count32(-7i32, 7i32) != 14u32 || count32(7i32, -7i32) != 0u32 { return 8u8; }
    let mut s = 0i64;
    for i in -9223372036854775807i64..-9223372036854775804i64 { s += i + 9223372036854775807i64; }
    if s != 3i64 { return 9u8; }
    let mut m = 0i64;
    for i in 9223372036854775805i64..=9223372036854775807i64 { m += i - 9223372036854775804i64; }
    if m != 6i64 { return 10u8; }
    let mut t = 0isize;
    for i in -4isize..4isize {
        if i == -2isize { continue; }
        if i == 2isize { break; }
        for j in i..0isize { t += j; }
        t += i;
    }
    if t != -24isize { return 11u8; }
    0u8
}
