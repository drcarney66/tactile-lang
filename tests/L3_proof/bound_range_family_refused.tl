//! A rule's variables range over their types: this family's only rule needs a `u8` above 300.
#![oracle(unproved("law `it_holds`"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub ghost enum Impossible() -> Prop {
    mk(p: (u8, u8)) requires p.0 > 300 ensures Impossible(),
}

pub law it_holds()
    ensures Impossible()
{
    Impossible::mk((301, 0));
}

pub fn main() -> u8 {
    0u8
}
