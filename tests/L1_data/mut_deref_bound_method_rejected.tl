//! A `&mut self` method is not called through a `T: Deref` bound.
#![oracle(check_err("unknown-mutability"))]

use lang::deref::Deref;
use lang::int::{u8, u64};

pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

pub struct R<'a> { pub p: &'a S }
impl<'a> Deref for R<'a> {
    type Target = S;
    fn deref(&self) -> (r: &S) { self.p }
}

fn poke<T: Deref<Target = S>>(mut x: T) {
    x.set();
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(R { p: &a });
    assert(a.n == 0u64);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
