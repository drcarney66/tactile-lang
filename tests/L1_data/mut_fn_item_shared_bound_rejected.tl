//! A function that takes `&mut S` does not meet a `Fn(&S)` bound.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }
fn set(s: &mut S) { s.n = 5u64; }

fn apply<F: Fn(&S)>(x: &S, f: F) { f(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    apply(&a, set);
    assert(a.n == 0u64);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
