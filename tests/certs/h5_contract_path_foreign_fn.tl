#![oracle(unproved("unexpressible ensures in f"))]
//! H5: a contract naming `std::cmp::max` must not mean a submodule's `max`.
use lang::int::{u8, u64};

mod local {
    use lang::int::u64;

    pub fn max(a: u64, b: u64) -> u64 {
        0u64
    }
}

pub fn f(a: u64, b: u64) -> (r: u64)
    ensures r == std::cmp::max(a, b)
{
    local::max(a, b)
}

pub fn main() -> u8 { 0u8 }
