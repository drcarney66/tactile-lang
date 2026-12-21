//! A `match` on a single-variant enum is not modelled: `Get(0)` is its field, not a tag.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{i8, u8};

enum W { V(u8) }

pub fn g(x: u8) -> (r: W)
    requires x == 3u8
    ensures match r { W::V(_) => false, _ => true }
{
    W::V(x)
}

pub fn main() -> u8 { let w = g(3u8); 0u8 }
