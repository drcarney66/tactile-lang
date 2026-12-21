//! Nothing types what a call of a fn value returns, so it may not be taken as `&mut`.
#![oracle(check_err("unknown-result"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub const C: S = S { n: 0u64 };

fn get() -> (r: &'static S) { &C }

fn poke() { let f = get; let r: &mut S = f(); r.n = 5u64; }

pub fn main() -> u8 {
    poke();
    if C.n == 5u64 { 0u8 } else { 1u8 }
}
