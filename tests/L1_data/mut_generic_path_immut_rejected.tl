//! `&x` is not passed to a generic path call that takes `&mut S`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Bump { fn bump(s: &mut S); }
pub struct B;
impl Bump for B { fn bump(s: &mut S) { s.n = 5u64; } }

fn run<T: Bump>(x: S) -> (r: u64) { T::bump(&x); x.n }

pub fn main() -> u8 {
    let k = run::<B>(S { n: 0u64 });
    if k == 5u64 { 0u8 } else { 1u8 }
}
