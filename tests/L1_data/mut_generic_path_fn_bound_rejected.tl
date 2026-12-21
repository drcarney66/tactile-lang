//! A generic-path call checks its `Fn` bounds: a closure may not take more `&mut` than they say.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Ap { fn ap<F: Fn(&S)>(x: &S, f: F); }
pub struct B;
impl Ap for B { fn ap<F: Fn(&S)>(x: &S, f: F) { f(x); } }

fn run<T: Ap>(a: &S) { T::ap(a, |p: &mut S| p.n = 5u64); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    run::<B>(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
