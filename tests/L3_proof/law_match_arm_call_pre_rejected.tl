//! A match on a machine integer proves no arm, so a call in an arm is refused.
#![oracle(unproved("the `requires` of `small_law` is not checked"))]

use lang::int::{u8, u64};
use lang::ghost_num::Nat;

law small_law(x: Nat)
    requires x < 10
    ensures x == x
{ }

law uses(y: u64)
    ensures y == y
{
    match y {
        0u64 => { small_law(100); }
        _ => { }
    }
}

pub fn main() -> u8 { 0u8 }
