//! `T::bump(x)` does not pass a `&S` where the trait function takes `&mut S`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Bump { fn bump(s: &mut S); }
pub struct B;
impl Bump for B { fn bump(s: &mut S) { s.n = 5u64; } }

fn run<T: Bump>(x: &S) { T::bump(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    run::<B>(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
