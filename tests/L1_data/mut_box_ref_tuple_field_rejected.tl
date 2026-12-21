//! A tuple field reached through `Box<&T>` is behind a `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;

pub struct S(pub u64);

pub fn main() -> u8 with Alloc {
    let s = S(0u64);
    let mut b: Box<&S> = Box::new(&s);
    b.0 = 5u64;
    if s.0 == 5u64 { 0u8 } else { 1u8 }
}
