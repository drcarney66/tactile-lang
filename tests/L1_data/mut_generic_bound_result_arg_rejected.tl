//! What a generic returns from a closure returning `&` may not be passed as `&mut`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn set(s: &mut S) { s.n = 5u64; }

fn choose<U, F: FnOnce() -> U>(f: F) -> (r: U) { f() }

fn poke(x: &S) { set(choose(|| x)); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
