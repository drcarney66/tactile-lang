//! x86_64 execution test: the last values each checked operation accepts, and the wrapping forms
//! past them, stop in neither back end. `main` returns the number of the first failing check, or 0.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i16, i32, i64};

fn add8(a: u8, b: u8) -> u8 { a + b }
fn sub8(a: u8, b: u8) -> u8 { a - b }
fn mul16(a: u16, b: u16) -> u16 { a * b }
fn mul32(a: u32, b: u32) -> u32 { a * b }
fn add64(a: u64, b: u64) -> u64 { a + b }
fn mul64(a: u64, b: u64) -> u64 { a * b }
fn addi8(a: i8, b: i8) -> i8 { a + b }
fn subi16(a: i16, b: i16) -> i16 { a - b }
fn muli32(a: i32, b: i32) -> i32 { a * b }
fn addi64(a: i64, b: i64) -> i64 { a + b }
fn subi64(a: i64, b: i64) -> i64 { a - b }
fn muli64(a: i64, b: i64) -> i64 { a * b }
fn divi8(a: i8, b: i8) -> i8 { a / b }
fn remi64(a: i64, b: i64) -> i64 { a % b }
fn neg32(a: i32) -> i32 { -a }
fn shl64(a: u64, s: u32) -> u64 { a << s }
fn shr8(a: u8, s: u32) -> u8 { a >> s }
fn sar8(a: i8, s: u32) -> i8 { a >> s }
fn sar64(a: i64, s: u32) -> i64 { a >> s }

fn narrowing(u: u64, s: i64) -> u8 {
    if u8::narrow(u) != 255u8 { return 1u8; }
    if i8::narrow(s) != (-127i8 - 1i8) { return 2u8; }
    if i8::narrow(u - 128u64) != 127i8 { return 3u8; }
    if u64::narrow(s + 128i64) != 0u64 { return 4u8; }
    if i64::narrow(u) != 255i64 { return 5u8; }
    if u32::narrow(u * 16843009u64) != 4294967295u32 { return 6u8; }
    if i32::narrow(s - 2147483520i64) != (-2147483647i32 - 1i32) { return 7u8; }
    0u8
}

fn compound(x: u8, y: i64, s: u32) -> u8 {
    let mut a = x;
    a += 55u8;
    a -= 255u8;
    a += 85u8;
    a *= 3u8;
    a /= 2u8;
    a %= 128u8;
    a <<= s - 6u32;
    a >>= s;
    let mut b = y;
    b += 1i64;
    b -= 1i64;
    b *= 1i64;
    if b != y { return 1u8; }
    a
}

fn at(xs: &[u64], i: usize) -> u64 { xs[i] }
fn sub_len(xs: &[u64], a: usize, b: usize) -> usize { let t: &[u64] = &xs[a..b]; t.len() }
fn put(xs: &mut [u8], i: usize, v: u8) { xs[i] = v; }

fn slices(n: usize) -> u8 {
    let a: [u64; 3usize] = [1u64, 2u64, 3u64];
    if at(a.as_slice(), n - 1usize) != 3u64 { return 1u8; }
    if a[n - 1usize] != 3u64 { return 2u8; }
    if sub_len(a.as_slice(), 0usize, n) != 3usize { return 3u8; }
    if sub_len(a.as_slice(), n, n) != 0usize { return 4u8; }
    let mut b: [u8; 3usize] = [0u8; 3usize];
    put(&mut b, n - 1usize, 7u8);
    b[n - 3usize] = 5u8;
    if b[2usize] != 7u8 || b[0usize] != 5u8 { return 5u8; }
    0u8
}

pub fn main() -> u8 {
    let max64 = 9223372036854775807i64;
    let min64 = -9223372036854775807i64 - 1i64;
    let min32 = -2147483647i32 - 1i32;
    let min8 = -127i8 - 1i8;
    if add8(200u8, 55u8) != 255u8 || sub8(7u8, 7u8) != 0u8 { return 1u8; }
    if mul16(255u16, 257u16) != 65535u16 { return 2u8; }
    if mul32(65535u32, 65537u32) != 4294967295u32 { return 3u8; }
    if add64(18446744073709551614u64, 1u64) != 18446744073709551615u64 { return 4u8; }
    if mul64(4294967295u64, 4294967297u64) != 18446744073709551615u64 { return 5u8; }
    if addi8(126i8, 1i8) != 127i8 || addi8(-127i8, -1i8) != min8 { return 6u8; }
    if subi16(-32767i16, 1i16) != (-32767i16 - 1i16) { return 7u8; }
    if muli32(-65536i32, 32768i32) != min32 { return 8u8; }
    if addi64(max64 - 1i64, 1i64) != max64 || addi64(min64, max64) != (-1i64) { return 9u8; }
    if subi64(-9223372036854775807i64, 1i64) != min64 { return 10u8; }
    if muli64(3037000499i64, 3037000499i64) != 9223372030926249001i64 { return 11u8; }
    if muli64(-4611686018427387904i64, 2i64) != min64 { return 12u8; }
    if muli64(2147483648i64, -4294967296i64) != min64 { return 13u8; }
    if muli64(2147483648i64, 4294967295i64) != 9223372034707292160i64 { return 14u8; }
    if divi8(min8, 1i8) != min8 || divi8(127i8, -1i8) != -127i8 { return 15u8; }
    if remi64(min64, 1i64) != 0i64 { return 16u8; }
    if neg32(2147483647i32) != -2147483647i32 { return 17u8; }
    if shl64(3u64, 63u32) != 9223372036854775808u64 || shr8(128u8, 7u32) != 1u8 { return 18u8; }
    if sar8(min8, 7u32) != -1i8 || sar64(min64, 63u32) != -1i64 { return 19u8; }
    if 250u8.wrapping_add(10u8) != 4u8 || 3u8.wrapping_sub(4u8) != 255u8 { return 20u8; }
    if 256u16.wrapping_mul(256u16) != 0u16 || max64.wrapping_add(1i64) != min64 { return 21u8; }
    if 1u32.wrapping_shl(33u32) != 2u32 || 8u64.wrapping_shr(65u32) != 4u64 { return 22u8; }
    if min32.wrapping_neg() != min32 || 1u32.wrapping_neg() != 4294967295u32 { return 23u8; }
    if min64.wrapping_div(-1i64) != min64 || min8.wrapping_rem(-1i8) != 0i8 { return 24u8; }
    let n = narrowing(255u64, -128i64);
    if n != 0u8 { return 30u8 + n; }
    if compound(200u8, max64 - 1i64, 7u32) != 1u8 { return 40u8; }
    let s = slices(3usize);
    if s != 0u8 { return 50u8 + s; }
    0u8
}
