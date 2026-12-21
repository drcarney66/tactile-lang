//! A field of a block or `if` value is a copy to the proof and x86_64, so it is not written.
#![oracle(check_err("assign-temporary"))]

use lang::int::{u8, u64};
use lang::copy::Copy;

#[derive(Copy)]
pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

fn poke(r: &S) {
    { *r }.n = 5u64;
    { *r }.set();
    (if true { *r } else { *r }).n = 5u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    let b = S { n: 0u64 };
    { b }.n = 5u64;
    { b }.set();
    if a.n == 0u64 && b.n == 0u64 { 0u8 } else { 1u8 }
}
