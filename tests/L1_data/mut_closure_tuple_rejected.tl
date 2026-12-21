//! A closure taken from a tuple, or copied, keeps its `&mut` parameter.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    let t = (|p: &mut S| p.n = 5u64, 0u64);
    (t.0)(&a);
    let g = |q: &mut S| q.n = 6u64;
    let h = g;
    h(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
