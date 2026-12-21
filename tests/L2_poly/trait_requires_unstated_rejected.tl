//! A call of an `impl` method checks only the `impl`'s `requires`: were the trait's not restated,
//! `s.take(100u64)` would pass against `requires x < 10u64`.
#![oracle(check_err("trait-requires"))]

use lang::int::{u8, u64};

pub trait Small {
    fn take(&self, x: u64) -> (r: u64)
        requires x < 10u64;
}

pub struct S { pub a: u64 }

impl Small for S {
    fn take(&self, x: u64) -> (r: u64) { x }
}

pub fn main() -> u8 {
    let s = S { a: 0u64 };
    let _ = s.take(100u64);
    0u8
}
