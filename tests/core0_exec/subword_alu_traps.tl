//! gate test: sub-word `i8`/`u8`/`i16`/`u16` checked ALU (`+`, `-`, `*`, `/`, `%`, `>>`)
//! without silent instruction drop on AArch64 (`FnCodegen` fail-closed + 64-bit extended range checks).
use lang::int::{i8, i16, u8, u16};

fn test8(a: i8, b: i8, c: i8) -> i8 {
    let q: i8 = a / b;
    let r: i8 = a % b;
    let s: i8 = c >> 2i8;
    q + r + s + 100i8
}

fn test_u8(a: u8, b: u8) -> u8 {
    let p: u8 = a * 3u8;
    let s: u8 = p + b;
    s - 10u8
}

fn test_i16(a: i16, b: i16) -> i16 {
    let p: i16 = a * b;
    let q: i16 = p / 7i16;
    let r: i16 = p % 7i16;
    let s: i16 = (a >> 2i16) + q + r;
    s
}

fn test_u16(a: u16, b: u16) -> u16 {
    let p: u16 = a * b;
    let q: u16 = p / 100u16;
    q + 5u16
}

pub fn main() -> u8 {
    // test8(-17, 5, -16): q=-3, r=-2, s=-4 => -9 + 100 = 91
    let r1: i8 = test8(-17i8, 5i8, -16i8);
    // test_u8(20, 15): 60 + 15 - 10 = 65
    let r2: u8 = test_u8(20u8, 15u8);
    // test_i16(-100, 3): p=-300, q=-42, r=-6, (-100 >> 2) = -25 => -73
    let r3: i16 = test_i16(-100i16, 3i16);
    // test_u16(200, 30): p=6000, q=60 => 65
    let r4: u16 = test_u16(200u16, 30u16);
    // 91 + 65 + (-73) + 65 = 148
    let total: i16 = (r1 as i16) + (r2 as i16) + r3 + r4.cast_signed();
    u8::truncate(total.cast_unsigned())
}
