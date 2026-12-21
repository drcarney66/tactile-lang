//! A family used left of an arrow in its own premise is not strictly positive.
#![oracle(unproved("left of an arrow"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub ghost enum Bad(n: Nat) -> Prop {
    mk(n: Nat) requires Bad(n) ==> false ensures Bad(n),
}

pub law any()
    ensures true
{
}

pub fn main() -> u8 {
    0u8
}
