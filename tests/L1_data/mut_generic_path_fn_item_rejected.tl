//! Nor may a fn item passed through a generic path call.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Ap { fn ap<F: Fn(&S)>(x: &S, f: F); }
pub struct B;
impl Ap for B { fn ap<F: Fn(&S)>(x: &S, f: F) { f(x); } }

fn set(s: &mut S) { s.n = 5u64; }

fn run<T: Ap>(a: &S) { T::ap(a, set); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    run::<B>(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
