#![oracle(unproved("a recursive ghost call may not lower the `decreases` measure"))]
//! A recursive ghost fn is modelled with fuel counted from its `decreases` measure, so each call
//! must lower it: `b` here does not change, and with that much fuel `depth(5, 0)` was 1.
use lang::ghost_num::Nat;
use lang::int::{u8, u64};

pub open(pub) ghost fn depth(a: Nat, b: Nat) -> Nat decreases b {
    if a > 0 { depth(a - 1, b) + 1 } else { 0 }
}

pub fn one() -> (r: u64)
    ensures r as Nat == depth(5, 0)
{
    1u64
}

pub fn main() -> u8 { u8::truncate(one()) }
