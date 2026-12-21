//! A closure result that borrows its argument keeps it from being written.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke() -> u64 {
    let mut v = S { n: 1u64 };
    let f = |p: &S| &p.n;
    let r = f(&v);
    v.n = 2u64;
    *r
}

pub fn main() -> u8 {
    if poke() == 1u64 { 0u8 } else { 1u8 }
}
