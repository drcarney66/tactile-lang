#![oracle(unproved("unexpressible ensures in f"))]
//! H5: `b::K` in a contract names the module's constant, not the root `K` of the same bare name.
use lang::int::{u8, u64};

pub const K: u64 = 0u64;

pub mod b {
    pub const K: lang::int::u64 = 1u64;
}

pub fn f() -> (r: u64)
    ensures r == b::K
{
    0u64
}

pub fn main() -> u8 { 0u8 }
