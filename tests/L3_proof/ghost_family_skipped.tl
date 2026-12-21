//! An `induction` the proof does not use is not checked, so the law is refused.
#![oracle(unproved("this `induction` is not checked"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub ghost enum Even(n: Nat) -> Prop {
    zero() ensures Even(0),
    step(n: Nat) requires Even(n) ensures Even(n + 2),
}

pub law skipped(n: Nat)
    requires h: Even(n)
    ensures Even(0)
{
    induction h using Even {
        zero() => {}
        step(m) => {}
    };
    Even::zero();
}

pub fn main() -> u8 {
    0u8
}
