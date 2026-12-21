//! A `&mut self` method does not borrow what a `Box<&T>` points to.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;

pub struct S { pub n: u64 }
impl S {
    fn set(&mut self) { self.n = 5u64; }
}

pub fn main() -> u8 with Alloc {
    let s = S { n: 0u64 };
    let mut b: Box<&S> = Box::new(&s);
    b.set();
    if s.n == 5u64 { 0u8 } else { 1u8 }
}
