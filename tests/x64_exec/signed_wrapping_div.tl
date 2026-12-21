//! x86_64 execution test: signed `wrapping_div`/`wrapping_rem` truncate toward zero, and `MIN`
//! over -1 gives `MIN` with remainder 0 at every width. `main` returns the number of the first
//! failing check, or 0.
//! expect: 0
use lang::int::{u8, u16, u32, i8, i16, i32, i64, isize};

struct S { v: i8 }

fn d8(a: i8, b: i8) -> i8 { a.wrapping_div(b) }
fn r8(a: i8, b: i8) -> i8 { a.wrapping_rem(b) }
fn d16(a: i16, b: i16) -> i16 { a.wrapping_div(b) }
fn r16(a: i16, b: i16) -> i16 { a.wrapping_rem(b) }
fn d32(a: i32, b: i32) -> i32 { a.wrapping_div(b) }
fn r32(a: i32, b: i32) -> i32 { a.wrapping_rem(b) }
fn d64(a: i64, b: i64) -> i64 { a.wrapping_div(b) }
fn r64(a: i64, b: i64) -> i64 { a.wrapping_rem(b) }
fn dsz(a: isize, b: isize) -> isize { a.wrapping_div(b) }
fn rsz(a: isize, b: isize) -> isize { a.wrapping_rem(b) }

/// Every `i8` dividend and nonzero divisor against checked division in `i32`, where none of them
/// overflows.
fn all_i8() -> bool {
    let mut ok = true;
    let mut n = 0u32;
    for i in 0u16..256u16 {
        for j in 0u16..256u16 {
            let a: i8 = u8::truncate(i).cast_signed();
            let b: i8 = u8::truncate(j).cast_signed();
            if b != 0i8 {
                let x: i32 = i32::narrow(a);
                let y: i32 = i32::narrow(b);
                if a.wrapping_div(b) != i8::truncate(x / y) { ok = false; }
                if a.wrapping_rem(b) != i8::truncate(x % y) { ok = false; }
                n += 1u32;
            }
        }
    }
    ok && n == 65280u32
}

fn minus_one() -> i8 { -1i8 }

pub fn main() -> u8 {
    let m8 = -127i8 - 1i8;
    let m16 = -32767i16 - 1i16;
    let m32 = -2147483647i32 - 1i32;
    let m64 = -9223372036854775807i64 - 1i64;
    if !all_i8() { return 1u8; }
    if d8(m8, -1i8) != m8 || r8(m8, -1i8) != 0i8 { return 2u8; }
    if d16(m16, -1i16) != m16 || r16(m16, -1i16) != 0i16 { return 3u8; }
    if d32(m32, -1i32) != m32 || r32(m32, -1i32) != 0i32 { return 4u8; }
    if d64(m64, -1i64) != m64 || r64(m64, -1i64) != 0i64 { return 5u8; }
    if d16(-7i16, 2i16) != (-3i16) || r16(-7i16, 2i16) != (-1i16) { return 6u8; }
    if d32(7i32, -2i32) != (-3i32) || r32(7i32, -2i32) != 1i32 { return 7u8; }
    if d64(-7i64, -2i64) != 3i64 || r64(-7i64, -2i64) != (-1i64) { return 8u8; }
    if d16(100i16, -1i16) != (-100i16) || r16(100i16, -1i16) != 0i16 { return 9u8; }
    if d32(m32, 1i32) != m32 || d64(m64, 2i64) != (-4611686018427387904i64) { return 10u8; }
    if d32(m32 + 1i32, -1i32) != 2147483647i32 { return 11u8; }
    if d64(m64, m64) != 1i64 || r64(5i64, m64) != 5i64 { return 12u8; }
    if dsz(-9isize, 2isize) != (-4isize) || rsz(-9isize, 2isize) != (-1isize) { return 13u8; }
    // A divisor of -1 reaching the operation from different places.
    let s = S { v: -1i8 };
    if m8.wrapping_div(s.v) != m8 { return 14u8; }
    let arr = [-1i8, 1i8];
    if m8.wrapping_div(arr[0usize]) != m8 { return 15u8; }
    let t = (minus_one(), 3u8);
    if m8.wrapping_div(t.0) != m8 { return 16u8; }
    if m8.wrapping_div(255u8.cast_signed()) != m8 { return 17u8; }
    if m8.wrapping_div(0i8.wrapping_sub(1i8)) != m8 { return 18u8; }
    if m8.wrapping_rem(m8.wrapping_add(127i8)) != 0i8 { return 19u8; }
    if m8.wrapping_div(minus_one()).wrapping_div(minus_one()) != m8 { return 20u8; }
    // The result is a canonical `i8`: it widens with its sign.
    if i64::narrow(d8(100i8, -1i8)) != (-100i64) { return 21u8; }
    if i64::narrow(m8.wrapping_div(s.v)) != (-128i64) { return 22u8; }
    0u8
}
