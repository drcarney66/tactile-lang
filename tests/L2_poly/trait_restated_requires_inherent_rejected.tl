//! The `impl` writes the trait's `requires` in the same words, but `self.x_ok` takes the inherent
//! method of `S`, which holds where the trait's does not.
#![oracle(check_err("trait-requires"))]

use lang::int::{u8, u64};

pub trait Small {
    ghost fn x_ok(&self, x: u64) -> bool;
    fn take(&self, x: u64) -> (r: u64)
        requires self.x_ok(x);
}

pub struct S { pub a: u64 }

impl S {
    pub ghost fn x_ok(&self, x: u64) -> bool { true }
}

impl Small for S {
    ghost fn x_ok(&self, x: u64) -> bool { x < 10u64 }
    fn take(&self, x: u64) -> (r: u64)
        requires self.x_ok(x)
    { x }
}

pub fn main() -> u8 { 0u8 }
