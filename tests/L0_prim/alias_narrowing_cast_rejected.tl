//! `as` to an alias was read as no conversion at all, so this false contract was proved.
#![oracle(check_err("narrowing-cast"))]

use lang::int::{u64, u8};

type Small = u8;

fn low(x: u64) -> (r: u64)
    requires x == 256u64
    ensures r == 256u64
{
    (x as Small) as u64
}

pub fn main() -> (code: u8)
    ensures code == 0u8
{
    0u8
}
