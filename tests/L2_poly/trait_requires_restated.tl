//! The control of `trait_requires_unstated_rejected`: an `impl` that restates the trait's
//! `requires`, under its own parameter names, is checked at every call.
#![oracle(pass)]

use lang::int::{u8, u64};

pub trait Small {
    fn take(&self, x: u64) -> (r: u64)
        requires x < 10u64;
}

pub struct S { pub a: u64 }

impl Small for S {
    fn take(&self, y: u64) -> (r: u64)
        requires y < 10u64
    { y }
}

pub fn main() -> u8 {
    let s = S { a: 0u64 };
    let _ = s.take(3u64);
    0u8
}
