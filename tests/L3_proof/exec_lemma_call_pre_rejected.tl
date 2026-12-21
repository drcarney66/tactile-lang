//! A lemma call in a `ghost` block owes the lemma's `requires`.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

ghost fn lem(x: u64)
    requires x < 10u64
{ }
fn f() { ghost { lem(100u64); } }
pub fn main() -> u8 { 0u8 }
