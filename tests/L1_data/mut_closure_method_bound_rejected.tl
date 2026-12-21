//! A method's `Fn(&S)` bound is checked against the closure passed to it.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub struct R;
impl R { fn each<F: Fn(&S)>(self, x: &S, f: F) { f(x); } }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    R.each(&a, |p: &mut S| p.n = 5u64);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
