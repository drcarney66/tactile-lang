//! x86_64 execution test: a chain of 40 method calls on one receiver. A walk that visits each
//! receiver twice needs 2^40 steps here and runs into the build time limit.
//! expect: 0
use lang::int::{i8, u8};
fn f(p: i8) -> i8 {
    ((((((((((((((((((((((((((((((((((((((((p).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))).wrapping_mul(31i8)).wrapping_add(i8::truncate(p))
}
pub fn main() -> u8 {
    if f(1i8) != (-63i8) { return 1u8; }
    0u8
}
