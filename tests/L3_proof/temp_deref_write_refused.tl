//! A write through a temporary `Box` was discarded without evaluating the call that made it:
//! `count` "proved" 0 where `mk` runs and the machine gives 1.
#![oracle(unproved("writing to this place is not modelled"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;

pub open(pub) fn mk(c: &mut u64) -> (r: Box<u64>) with Alloc
    requires *c < 10u64
    ensures *c == *old(c) + 1u64
{
    *c += 1u64;
    Box::new(1u64)
}

pub open(pub) fn count() -> (r: u64) with Alloc
    ensures r == 0u64
{
    let mut c = 0u64;
    *mk(&mut c) = 5u64;
    c
}

pub fn main() -> u8 with Alloc {
    if count() == 0u64 { 0u8 } else { 1u8 }
}
