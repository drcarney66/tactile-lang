//! A true `ensures` under an assumed `exists` whose body underflows at some values still passes.
#![oracle(pass)]

use lang::int::{u8, u64};

fn under_exists() -> (r: u8)
    requires exists x in 0u64..10u64 { x - 5u64 == 0u64 }
    ensures r == 0u8
{
    0u8
}

pub fn main() -> u8 { 0u8 }
