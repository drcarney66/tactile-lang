//! The `impl` writes the trait's `requires` in the same words, but `Self::LIMIT` takes the inherent
//! constant of `S`, which is larger than the trait's.
#![oracle(check_err("trait-requires"))]

use lang::int::{u8, u64};

pub trait Lim {
    const LIMIT: u64;
    fn take(&self, x: u64) -> (r: u64)
        requires x < Self::LIMIT;
}

pub struct S { pub a: u64 }

impl S {
    pub const LIMIT: u64 = 1000u64;
}

impl Lim for S {
    const LIMIT: u64 = 10u64;
    fn take(&self, x: u64) -> (r: u64)
        requires x < Self::LIMIT
    { x }
}

pub fn main() -> u8 { 0u8 }
