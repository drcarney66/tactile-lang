//! Indexing through a `Deref` with no `DerefMut` writes nothing.
#![oracle(check_err("assign-through-shared"))]

use lang::deref::Deref;
use lang::int::{u8, u64, usize};

pub struct W { pub a: [u64; 2] }

impl Deref for W {
    type Target = [u64; 2];
    fn deref(&self) -> (r: &[u64; 2])
        ensures *r == self.a
    { &self.a }
}

pub fn main() -> u8 {
    let mut w = W { a: [0u64; 2] };
    w[0usize] = 5u64;
    if w.a[0usize] == 5u64 { 0u8 } else { 1u8 }
}
