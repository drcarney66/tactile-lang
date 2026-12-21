//! A compound assignment through `Box<&T>` is refused.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;

pub struct S { pub n: u64 }

pub fn main() -> u8 with Alloc {
    let s = S { n: 1u64 };
    let mut b: Box<&S> = Box::new(&s);
    b.n += 4u64;
    if s.n == 5u64 { 0u8 } else { 1u8 }
}
