//! `T::bump(t, x)` does not pass a `&S` as `&mut S`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Bump { fn bump(self, s: &mut S); }
#[derive(Copy)]
pub struct B;
impl Bump for B { fn bump(self, s: &mut S) { s.n = 5u64; } }

fn run<T: Bump>(t: T, x: &S) { T::bump(t, x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    run(B, &a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
