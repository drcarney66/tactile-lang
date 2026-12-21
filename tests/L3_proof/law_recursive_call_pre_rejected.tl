//! A recursive call in an induction proof owes the law's `requires` at its arguments.
#![oracle(unproved("the `requires` of a call in this proof was not proved"))]

use lang::int::{u8, u64};
use lang::ghost_num::Nat;

law two(a: Nat, b: Nat)
    requires a < 100
    requires b < 100
    ensures a < 101
    decreases a
{
    if a == 0 {
        by crush
    } else {
        two(a - 1, b + 1000);
        by crush
    }
}

pub fn main() -> u8 { 0u8 }
