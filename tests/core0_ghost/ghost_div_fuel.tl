//! Core0 fixture for erased `ghost` state (ghost struct fields, ghost params,
//! `let ghost` locals) and the fuel-indexed partial-correctness `div` model.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64};

/// Struct carrying an executable payload `v` and an erased ghost witness `tag`.
pub struct TaggedVal {
    pub v: u64,
    ghost tag: u64,
}

/// Pure function manipulating a ghost parameter, `let ghost` local, and ghost struct field.
pub fn add_with_ghost(x: u64, ghost g: u64) -> (r: TaggedVal)
    requires x < u64::MAX
    ensures r.v == x + 1u64 && r.tag == g.wrapping_add(1u64)
{
    let ghost g2 = g.wrapping_add(1u64);
    TaggedVal { v: x + 1u64, ghost tag: g2 }
}

/// Plain baseline without ghost state (for zero-overhead ghost erasure comparison).
pub fn add_plain(x: u64) -> (r: u64)
    requires x < u64::MAX
    ensures r == x + 1u64
{
    x + 1u64
}

/// Recursive `with div` function carrying a ghost parameter and returning a ghost-tagged struct.
/// Verified under a fuel-indexed partial-correctness model (`Nat -> X -> Option<T>`).
pub fn countdown_div(x: u64, ghost g: u64) -> (r: TaggedVal) with div
    requires x <= 1000u64
    ensures r.v == 0u64 && r.tag == g
{
    if x == 0u64 {
        TaggedVal { v: 0u64, ghost tag: g }
    } else {
        countdown_div(x - 1u64, ghost g)
    }
}

pub fn main() -> u8 with div {
    let a = add_with_ghost(41u64, ghost 10u64);
    let b = add_plain(41u64);
    let c = countdown_div(5u64, ghost 77u64);
    if a.v == 42u64 && b == 42u64 && c.v == 0u64 {
        0u8
    } else {
        1u8
    }
}
