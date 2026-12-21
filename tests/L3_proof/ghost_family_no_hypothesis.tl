//! A recursive call at a case with no induction hypothesis adds nothing.
#![oracle(unproved("case `zero`"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub ghost enum Even(n: Nat) -> Prop {
    zero() ensures Even(0),
    step(n: Nat) requires Even(n) ensures Even(n + 2),
}

pub law absurd(n: Nat)
    requires h: Even(n)
    ensures false
{
    induction h using Even {
        zero() => {
            absurd(0);
        }
        step(m) => {
            absurd(m);
        }
    }
}

pub fn main() -> u8 {
    0u8
}
