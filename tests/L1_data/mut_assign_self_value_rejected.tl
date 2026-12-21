//! By-value `self` not declared `mut self` is not written.
#![oracle(check_err("assign-immutable"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

impl S {
    pub fn take(self) -> (r: u64) {
        self.n = 1u64;
        self.n
    }
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    u8::truncate(s.take())
}
