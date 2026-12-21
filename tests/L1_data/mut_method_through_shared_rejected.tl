//! A `&mut self` method borrows its receiver `&mut`, which a `&` reference does not allow.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

impl S {
    pub fn set(&mut self) {
        self.n = 1u64;
    }
}

fn poke(x: &S) {
    x.set();
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    poke(&s);
    0u8
}
