//! A field of a binding not declared `mut` is not assigned.
#![oracle(check_err("assign-immutable"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    s.n = 1u64;
    u8::truncate(s.n)
}
