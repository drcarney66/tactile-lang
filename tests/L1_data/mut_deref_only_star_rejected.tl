//! A type with `Deref` and no `DerefMut` is not written through `*`.
#![oracle(check_err("assign-through-shared"))]

use lang::deref::Deref;
use lang::int::{u8, u64};

pub struct W { pub n: u64 }

impl Deref for W {
    type Target = u64;
    fn deref(&self) -> (r: &u64)
        ensures *r == self.n
    { &self.n }
}

pub fn main() -> u8 {
    let mut w = W { n: 0u64 };
    *w = 5u64;
    if w.n == 5u64 { 0u8 } else { 1u8 }
}
