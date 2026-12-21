//! An induction case that does not follow from its hypothesis is refused.
#![oracle(unproved("case `step`"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub ghost enum Even(n: Nat) -> Prop {
    zero() ensures Even(0),
    step(n: Nat) requires Even(n) ensures Even(n + 2),
}

pub law not_two(n: Nat)
    requires h: Even(n)
    ensures n != 2
{
    induction h using Even {
        zero() => {}
        step(m) => {}
    }
}

pub fn main() -> u8 {
    0u8
}
