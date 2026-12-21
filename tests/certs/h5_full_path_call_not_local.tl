#![oracle(unproved("unsupported extern call in f: std::cmp::max"))]
//! H5: the body calls `std::cmp::max`; the functional model must not substitute the submodule's
//! `max` for it by its last segment.
use lang::int::{u8, u64};

mod local {
    use lang::int::u64;

    pub fn max(a: u64, b: u64) -> u64 {
        0u64
    }
}

pub fn f(a: u64, b: u64) -> (r: u64)
    ensures r == local::max(a, b)
{
    std::cmp::max(a, b)
}

pub fn main() -> u8 { 0u8 }
