//! An assumed `exists` needs only one instance to be defined. It was assumed with the definedness
//! of every instance: `x - 5` underflows below 5, so the body was verified under `false`, and the
//! function was proved to return 1 while it returns 0.
#![oracle(unproved("proof failed for law `under_exists_safe_post_0`"))]

use lang::int::{u8, u64};

fn under_exists() -> (r: u8)
    requires exists x in 0u64..10u64 { x - 5u64 == 0u64 }
    ensures r == 1u8
{
    0u8
}

pub fn main() -> u8 { 0u8 }
