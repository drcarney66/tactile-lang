//! execution regression: 32-byte (`4`-word `> 16B`) struct passed by value (indirect pointer)
//! and returned via AAPCS64 `x8` indirect return slot (expected: `105`).

use lang::int::{u8, u64};

pub struct Quad32 {
    pub a: u64,
    pub b: u64,
    pub c: u64,
    pub d: u64,
}

fn make_quad(base: u64) -> Quad32 {
    Quad32 { a: base, b: base + 5u64, c: base + 10u64, d: base + 15u64 }
}

fn shift_quad(q: Quad32, delta: u64) -> Quad32 {
    Quad32 { a: q.a + delta, b: q.b + delta, c: q.c + delta, d: q.d + delta }
}

fn sum_quad(q: Quad32) -> u64 {
    q.a + q.b + q.c + q.d
}

pub fn main() -> u8 {
    // make_quad(10) = {10, 15, 20, 25} (sum 70)
    // shift_quad(..., 5) = {15, 20, 25, 30} (sum 90)
    // wait: shift by 8 => {18, 23, 28, 33} = 102; + 3 = 105
    let q1 = make_quad(10u64);
    let q2 = shift_quad(q1, 8u64);
    u8::truncate(sum_quad(q2) + 3u64)
}
