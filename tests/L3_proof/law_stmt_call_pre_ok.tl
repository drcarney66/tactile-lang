//! Calls in law proofs whose `requires` hold: a proven law, a ghost proof function, a branch, and a
//! recursive call. A call named as a hint to a tactic is not a call.
#![oracle(pass)]

use lang::int::{u8, u64};
use lang::ghost_num::Nat;

ghost fn lem2(x: u64)
    requires x < 10u64
    ensures x < 11u64
{ }

law small_law(x: Nat)
    requires x < 10
    ensures x < 11
{ }

law calls_fn(y: u64)
    ensures y == y
{
    lem2(5u64);
}

law calls_law(y: Nat)
    requires y < 5
    ensures y < 11
{
    small_law(y);
}

law calls_tail(y: Nat)
    requires y < 5
    ensures y < 11
{
    small_law(y)
}

law hinted(y: Nat)
    requires y < 5
    ensures y < 11
{
    assert(y < 11) by crush([small_law(y)]);
    by crush([small_law(y)])
}

law in_branch(y: Nat)
    ensures y == y
{
    if y < 10 {
        small_law(y);
    }
    assert(y == y);
}

law two(a: Nat, b: Nat)
    requires a < 100
    requires b < 100
    ensures a < 101
    decreases a
{
    if a == 0 {
        by crush
    } else {
        two(a - 1, b);
        by crush
    }
}

pub fn main() -> u8 { 0u8 }
