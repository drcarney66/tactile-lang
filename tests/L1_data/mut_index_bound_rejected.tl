//! A `T: Index` with no `IndexMut` bound is not written by index.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use lang::ops::Index;

fn poke<T: Index<usize, Output = u64> + ?Sized>(x: &mut T) {
    x[0usize] = 5u64;
}

pub struct W<'a> { pub a: &'a [u64; 2] }
impl<'a> Index<usize> for W<'a> {
    type Output = u64;
    fn index(&self, i: usize) -> (r: &u64) { &self.a[0usize] }
}

pub fn main() -> u8 {
    let a = [0u64; 2];
    let mut w = W { a: &a };
    poke(&mut w);
    assert(a[0usize] == 0u64);
    if a[0usize] == 0u64 { 0u8 } else { 1u8 }
}
