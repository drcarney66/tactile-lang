//! A `&mut self` method does not borrow `{ *r }`, which may be `*r` itself.
#![oracle(check_err("borrow-mut-temporary"))]

use lang::int::{u8, u64};
use lang::copy::Copy;

#[derive(Copy)]
pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

fn poke(r: &S) {
    { *r }.set();
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    assert(a.n == 0u64);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
