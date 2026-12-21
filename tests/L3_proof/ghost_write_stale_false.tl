//! A write to a ghost field was dropped, so a `&mut` function could claim the field unchanged.
#![oracle(unproved("proof failed for law `bump`"))]

use lang::int::{u8, u64};

pub struct G {
    pub a: u64,
    ghost g: u64,
}

pub open(pub) fn bump(s: &mut G)
    ensures s.a == 5u64 && s.g == old(s).g
{
    s.a = 5u64;
    ghost { s.g = 9u64; }
}

pub fn main() -> u8 {
    0u8
}
