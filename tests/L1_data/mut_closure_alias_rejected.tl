//! A copy of a closure keeps its `&mut` parameter.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    let g = |q: &mut S| q.n = 5u64;
    let h = g;
    h(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
