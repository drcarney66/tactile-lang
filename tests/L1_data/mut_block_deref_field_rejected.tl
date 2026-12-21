//! A field of `{ *r }` is a copy: writing it through would write `r`, which is `&`.
#![oracle(check_err("assign-temporary"))]

use lang::int::{u8, u64};
use lang::copy::Copy;

#[derive(Copy)]
pub struct S { pub n: u64 }

fn poke(r: &S) {
    { *r }.n = 5u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    assert(a.n == 0u64);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
