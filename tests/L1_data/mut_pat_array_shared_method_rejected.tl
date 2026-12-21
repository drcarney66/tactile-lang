//! A `&mut self` method does not borrow an element matched under `&`.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64, usize};

pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

fn f(s: &[S; 1]) {
    match s {
        [mut a] => a.set(),
    }
}

pub fn main() -> u8 {
    let x = [S { n: 0u64 }];
    f(&x);
    if x[0usize].n == 5u64 { 0u8 } else { 1u8 }
}
