//! `&self` is a `&` reference: its fields are not written.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

impl S {
    pub fn set(&self) {
        self.n = 1u64;
    }
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    s.set();
    0u8
}
