//! So does the `&` result of an `Fn`-bounded parameter.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke<F: Fn(&S) -> &u64>(f: F) -> u64 {
    let mut v = S { n: 1u64 };
    let r = f(&v);
    v.n = 2u64;
    *r
}

pub fn main() -> u8 {
    if poke(|p: &S| &p.n) == 1u64 { 0u8 } else { 1u8 }
}
