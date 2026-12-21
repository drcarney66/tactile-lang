//! A `&mut self` method is not called on an item of `iter`.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub struct S { pub n: u64 }
impl S {
    fn set(&mut self) { self.n = 5u64; }
}

fn f(v: &Vec<S>) {
    for mut s in v.iter() {
        s.set();
    }
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<S> = Vec::new();
    v.push(S { n: 0u64 });
    f(&v);
    if v[0usize].n == 5u64 { 0u8 } else { 1u8 }
}
