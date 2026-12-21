//! A `&mut` method on a field of a temporary wrote the field back into a second evaluation of
//! `make`: `count` "proved" 2 where the machine gives 1.
#![oracle(unproved("writing into a temporary value is not modelled"))]

use lang::int::{u8, u64};

pub struct Inner { pub n: u64 }
pub struct Outer { pub i: Inner }

impl Inner {
    pub open(pub) fn set(&mut self)
        ensures self.n == 0u64
    {
        self.n = 0u64;
    }
}

pub open(pub) fn make(c: &mut u64) -> (r: Outer)
    requires *c < 10u64
    ensures *c == *old(c) + 1u64
{
    *c += 1u64;
    Outer { i: Inner { n: 1u64 } }
}

pub open(pub) fn count() -> (r: u64)
    ensures r == 2u64
{
    let mut c = 0u64;
    make(&mut c).i.set();
    c
}

pub fn main() -> u8 {
    if count() == 2u64 { 0u8 } else { 1u8 }
}
