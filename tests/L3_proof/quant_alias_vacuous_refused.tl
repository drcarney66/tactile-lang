//! A variable of an alias of `u8` is a `u8`: the `requires` holds, so the `ensures` must.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{u8, u64};

pub type Byte = u8;

pub fn f() -> (r: u64)
    requires forall x: Byte { x as u64 <= 255u64 }
    ensures r <= 255u64
{
    1000u64
}

pub fn main() -> u8 { 0u8 }
