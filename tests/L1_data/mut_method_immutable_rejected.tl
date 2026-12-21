//! A `&mut self` method borrows a binding not declared `mut`.
#![oracle(check_err("borrow-mut-immutable"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

impl S {
    pub fn set(&mut self) {
        self.n = 1u64;
    }
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    s.set();
    u8::truncate(s.n)
}
