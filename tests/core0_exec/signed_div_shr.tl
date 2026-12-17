//! execution regression: signed `Sg::S` division (`sdiv`), remainder (`sdiv` + `msub`),
//! arithmetic right shift (`asrv`), and signed comparisons across `i64` and `i32` (expected: `139`).

use lang::int::{u8, i32, i64};

fn sdiv_shr(x: i64, y: i64, z: i64) -> i64 {
    let q: i64 = x / y;
    let s: i64 = z >> 2i64;
    let bonus: i64 = if q < s { 50i64 } else { 10i64 };
    q + s + 100i64 + bonus
}

fn sdiv_rem_shr_i32(a: i32, b: i32, c: i32) -> i32 {
    let q: i32 = a / b;
    let r: i32 = a % b;
    let s: i32 = c >> 1i32;
    q + r + s
}

pub fn main() -> u8 {
    // -21 / 3 = -7, -16 >> 2 = -4, -7 < -4 => bonus=50 => -7 + -4 + 100 + 50 = 139
    let v64 = sdiv_shr(-21i64, 3i64, -16i64);
    // -23 / 4 = -5, -23 % 4 = -3, -8 >> 1 = -4 => -12
    let v32 = sdiv_rem_shr_i32(-23i32, 4i32, -8i32);
    let adj: i64 = if v32 == -12i32 { 0i64 } else { 100i64 };
    u8::truncate((v64 + adj).cast_unsigned())
}
