//! A premise that quantifies over a compound value ranges over its machine values only: read over
//! all pairs of naturals it was false, and the law proved anything.
#![oracle(unproved("law `vacuous`"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub law at(q: (u8, u8)) requires forall p: (u8, u8) { p.0 < 256 } ensures q.0 < 256 {}

pub law vacuous() requires forall p: (u8, u8) { p.0 < 256 } ensures 1 == 2 {
    at((300, 0));
}

pub fn main() -> u8 {
    0u8
}
