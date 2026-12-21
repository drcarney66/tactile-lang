//! A branch nested in a proof step is not walked, so a call there is refused.
#![oracle(unproved("the `requires` of `small_law` is not checked"))]

use lang::int::{u8, u64};
use lang::ghost_num::Nat;

law small_law(x: Nat)
    requires x < 10
    ensures x == x
{ }

law uses(y: Nat)
    ensures y == y
{
    if y > 3 {
        if y > 4 {
            small_law(y);
        }
    }
    assert(y == y);
}

pub fn main() -> u8 { 0u8 }
