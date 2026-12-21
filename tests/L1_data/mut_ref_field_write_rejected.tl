//! A field of reference type is `&`: a write through it is refused even from a `mut` binding.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }
pub struct W { pub r: &S }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    let mut w = W { r: &a };
    w.r.n = 1u64;
    0u8
}
