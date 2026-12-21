//! A turbofished generic path call does not pass a `&S` as `&mut S`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Bump { fn bump<T>(s: &mut S, t: T); }
pub struct B;
impl Bump for B { fn bump<T>(s: &mut S, t: T) { s.n = 5u64; } }

fn run<T: Bump>(x: &S) { T::bump::<u64>(x, 1u64); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    run::<B>(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
