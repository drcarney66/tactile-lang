//! A ghost write in code Core0 erases, here the initializer of a ghost `let`, is refused.
#![oracle(unproved("an update of ghost state is not modelled here"))]

use lang::int::{u8, u64};

pub struct G {
    pub a: u64,
    ghost g: u64,
}

pub open(pub) fn bump(s: &mut G)
    ensures s.g == old(s).g
{
    let ghost v = { s.g = 9u64; 1u64 };
}

pub fn main() -> u8 {
    0u8
}
