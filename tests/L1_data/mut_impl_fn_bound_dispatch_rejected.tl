//! An impl over `F: Fn(&S)` does not apply to a closure taking `&mut S`.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Run { fn run(self, x: &S); }
pub struct W<F> { pub f: F }
impl<F: Fn(&S)> Run for W<F> { fn run(self, x: &S) { let W { f } = self; f(x); } }

fn go<T: Run>(t: T, x: &S) { t.run(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    go(W { f: |p: &mut S| p.n = 5u64 }, &a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
