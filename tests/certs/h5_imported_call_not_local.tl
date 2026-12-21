#![oracle(unproved("unsupported extern call in f: max"))]
//! H5: the body calls the imported `std::cmp::max`, so the false contract cannot be proven from
//! the submodule's `max`, which only shares its name.
use lang::int::{u8, u64};
use std::cmp::max;

mod local {
    use lang::int::u64;

    pub fn max(a: u64, b: u64) -> u64 {
        0u64
    }
}

pub fn f(a: u64, b: u64) -> (r: u64)
    ensures r == 0u64
{
    max(a, b)
}

pub fn main() -> u8 { 0u8 }
