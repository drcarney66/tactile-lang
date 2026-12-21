//! A function declared later still returns the type it writes.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(x: &S) { let r: &mut S = S::same(x); r.n = 5u64; }

impl S { fn same(s: &S) -> (r: &S) { s } }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
