//! The C back end binds a named constant in a pattern instead of comparing with it: `pick(7)` ran
//! to 1 while its proof said 0.
#![oracle(unproved("constant patterns are not supported"))]

use lang::int::{u8, u64};

pub const K: u64 = 5u64;

pub fn pick(n: u64) -> (r: u64)
    ensures n != 5u64 ==> r == 0u64
{
    match n {
        K => 1u64,
        _ => 0u64,
    }
}

pub fn main() -> u8 { 0u8 }
