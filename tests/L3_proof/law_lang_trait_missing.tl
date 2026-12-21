//! Nothing proves a law of another crate's trait for an impl that leaves it out.
#![oracle(rejected)]

use lang::cmp::Eq;
use lang::int::{u64, u8};

pub struct S { pub tag: u64 }

impl Eq for S {
    open fn eq(&self, other: &S) -> bool { true }
}

pub fn main() -> u8 {
    let a = S { tag: 1u64 };
    let b = S { tag: 2u64 };
    if a.eq(&b) { 1u8 } else { 0u8 }
}
