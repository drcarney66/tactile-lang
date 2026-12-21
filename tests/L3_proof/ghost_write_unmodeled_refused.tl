//! Only `ghost p.g = e` on a ghost field is modelled. Other writes to ghost state, such as this
//! one under a ghost `if`, are refused.
#![oracle(unproved("an update of ghost state is not modelled here"))]

use lang::int::{u8, u64};

pub struct G {
    pub a: u64,
    ghost g: u64,
}

pub open(pub) fn bump(s: &mut G)
    ensures s.g == old(s).g
{
    ghost if s.a == 0u64 {
        s.g = 9u64;
    }
}

pub fn main() -> u8 {
    0u8
}
