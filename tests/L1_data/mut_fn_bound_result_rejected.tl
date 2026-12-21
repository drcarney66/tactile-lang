//! An `Fn` bound returning `&S` gives a `&`, not a `&mut`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn via<F: Fn(&S) -> &S>(x: &S, f: F) { let r: &mut S = f(x); r.n = 5u64; }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    via(&a, |p| p);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
