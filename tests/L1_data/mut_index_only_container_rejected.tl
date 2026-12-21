//! A container with only `Index` is not written by index.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use lang::ops::Index;

pub struct W { pub a: [u64; 2] }
impl Index<usize> for W {
    type Output = u64;
    fn index(&self, i: usize) -> (r: &u64)
        requires self.index_ok(i)
    { &self.a[0usize] }
}

pub fn main() -> u8 {
    let mut w = W { a: [0u64; 2] };
    w[0usize] = 5u64;
    if w.a[0usize] == 5u64 { 0u8 } else { 1u8 }
}
