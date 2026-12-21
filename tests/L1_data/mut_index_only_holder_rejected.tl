//! A container with only `Index` is not written by index, whatever it holds.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use lang::ops::Index;

pub struct W<'a> { pub a: &'a [u64; 2] }
impl<'a> Index<usize> for W<'a> {
    type Output = u64;
    fn index(&self, i: usize) -> (r: &u64) requires self.index_ok(i) { &self.a[0usize] }
}

pub fn main() -> u8 {
    let a = [0u64; 2];
    let mut w = W { a: &a };
    w[0usize] = 5u64;
    if a[0usize] == 5u64 { 0u8 } else { 1u8 }
}
