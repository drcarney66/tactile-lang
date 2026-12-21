//! A `&mut self` method held as a value is not called on a `&S`.
#![oracle(check_err("unknown-parameter"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

fn poke(x: &S) {
    let f = S::set;
    f(x);
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
