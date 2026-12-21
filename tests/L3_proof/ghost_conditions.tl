//! Conditions, ghost fields and ghost calls of the right types.
#![oracle(pass)]

use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u8, u64};

struct Counted { ghost n: Nat, v: u64 } invariant { self.v < 100u64 }

ghost fn pick(b: bool, x: u64) -> u64 { if b && true { x } else { 0u64 } }

ghost fn apply(f: ghost fn(u64) -> bool, x: u64) -> bool { f(x) }

fn make() -> (r: Counted)
    ensures r.v == 1u64
{
    Counted { ghost n: 5, v: 1u64 }
}

fn f(x: u64) -> (r: u64)
    requires x < 10u64 && (x > 3u64 ==> x > 2u64)
    ensures r == x
{
    assert x < 10u64;
    x
}

pub fn main() -> u8 {
    0u8
}
