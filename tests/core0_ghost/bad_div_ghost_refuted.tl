//! Core0 negative fixture: recursive `with div` function with an erased `ghost`
//! field whose `ensures` postcondition is FALSE MUST be refuted (`verdict=refuted`).
#![oracle(refuted)]

use lang::int::{u8, u64};

/// Struct carrying an executable payload `v` and an erased ghost witness `tag`.
pub struct TaggedVal {
    pub v: u64,
    ghost tag: u64,
}

/// Bogus `with div` function: returns `ghost tag: g` while claiming `r.tag == g + 99u64`.
/// MUST be refuted by Core0 symbolic/ghost soundness verification.
pub fn bad_countdown_div(x: u64, ghost g: u64) -> (r: TaggedVal) with div
    requires x <= 1000u64
    ensures r.v == 0u64 && r.tag == g + 99u64
{
    if x == 0u64 {
        TaggedVal { v: 0u64, ghost tag: g }
    } else {
        bad_countdown_div(x - 1u64, ghost g)
    }
}

pub fn main() -> u8 with div {
    let c = bad_countdown_div(3u64, ghost 7u64);
    if c.v == 0u64 { 0u8 } else { 1u8 }
}
