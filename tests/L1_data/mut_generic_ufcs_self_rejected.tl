//! `T::bump(x)` does not take a `&T` for a `&mut self` method.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Bump { fn bump(&mut self); }
impl Bump for S { fn bump(&mut self) { self.n = 5u64; } }

fn run<T: Bump>(x: &T) { T::bump(x); }

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    run(&a);
    assert(a.n == 0u64);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
