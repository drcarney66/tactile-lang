//! A `&mut self` method is not passed where the bound passes `&S`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

fn apply<F: FnOnce(&S)>(x: &S, f: F) { f(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    apply(&a, S::set);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
