//! A recursive call that applies no induction hypothesis may not lower the measure.
#![oracle(unproved("applies no induction hypothesis"))]

use lang::int::{u8, u64};
use lang::ghost_num::Nat;

law two(a: Nat)
    ensures a == a
    decreases a
{
    two(a + 1);
    by crush
}

pub fn main() -> u8 { 0u8 }
