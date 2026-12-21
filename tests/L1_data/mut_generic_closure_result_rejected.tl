//! A closure may not return `&` where a type parameter is bound to `&mut`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn choose<U, F: FnOnce() -> U>(u: U, f: F) -> U { f() }

fn poke(x: &S) {
    let mut b = S { n: 0u64 };
    let r: &mut S = choose(&mut b, || x);
    r.n = 5u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
