//! `min` at `i64` returns -1 here. Its order contract, read unsigned, once proved the result is 5.
#![oracle(rejected)]
use lang::int::{i64, u64, u8};
use std::cmp::min;

pub fn main() -> u8 {
    let a: i64 = 18446744073709551615u64.cast_signed();
    let r = min(a, 5i64);
    assert(r == 5i64);
    if r == 5i64 { 0u8 } else { 1u8 }
}
