//! A `T: Deref` with no `DerefMut` bound is not written through `*`.
#![oracle(check_err("assign-through-shared"))]

use lang::deref::Deref;
use lang::int::{u8, u64};

pub struct R<'a> { pub p: &'a u64 }
impl<'a> Deref for R<'a> {
    type Target = u64;
    fn deref(&self) -> (r: &u64) { self.p }
}

fn poke<T: Deref<Target = u64>>(mut x: T) {
    *x = 5u64;
}

pub fn main() -> u8 {
    let a = 0u64;
    poke(R { p: &a });
    assert(a == 0u64);
    if a == 0u64 { 0u8 } else { 1u8 }
}
