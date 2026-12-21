//! A field of `{ b }` is a copy of `b`: the C back end would write `b` itself.
#![oracle(check_err("assign-temporary"))]

use lang::int::{u8, u64};
use lang::copy::Copy;

#[derive(Copy)]
pub struct S { pub n: u64 }

pub fn main() -> u8 {
    let b = S { n: 0u64 };
    { b }.n = 5u64;
    assert(b.n == 0u64);
    if b.n == 0u64 { 0u8 } else { 1u8 }
}
