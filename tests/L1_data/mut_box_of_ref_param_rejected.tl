//! A `&mut Box<&T>` does not make what the `&` points to writable.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;

pub struct S { pub n: u64 }

fn poke(b: &mut Box<&S>) {
    b.n = 5u64;
}

pub fn main() -> u8 with Alloc {
    let s = S { n: 0u64 };
    let mut b: Box<&S> = Box::new(&s);
    poke(&mut b);
    if s.n == 5u64 { 0u8 } else { 1u8 }
}
