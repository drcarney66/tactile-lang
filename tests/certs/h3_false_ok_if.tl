#![oracle(unproved("nothing checks it"))]
//! H3: `ok_if` is never proven, yet callers without a `with trap` row rely on it.
use lang::int::{u8, u32};

pub fn bump(x: u32) -> (r: u32) with trap
    ok_if x == x
{
    x + 1u32
}

pub fn caller() -> u32 { bump(4294967295u32) }

pub fn main() -> u8 { 0u8 }
