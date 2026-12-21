//! A closure stored in a struct is checked against the bound it is passed under.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub struct W<F> { pub f: F }

fn run<F: Fn(&S)>(w: W<F>, x: &S) { let W { f } = w; f(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    let w = W { f: |p: &mut S| p.n = 5u64 };
    run(w, &a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
