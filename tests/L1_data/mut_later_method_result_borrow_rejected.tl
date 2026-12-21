//! So does the `&` result of a method declared later.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke() -> u64 {
    let mut v = S { n: 1u64 };
    let r = S::first(&v);
    v.n = 2u64;
    *r
}

impl S { fn first(s: &S) -> &u64 { &s.n } }

pub fn main() -> u8 {
    if poke() == 1u64 { 0u8 } else { 1u8 }
}
