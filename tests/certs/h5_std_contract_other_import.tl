#![oracle(unproved("proof failed for law `other__f_safe_sub_1`"))]
//! H5: `std::cmp::max`'s postconditions are assumed only where the call can mean nothing else.
//! Here the module's `max` comes from another crate, so `m - a` may underflow.
use lang::int::{u8, u64};
use std::cmp::max;

mod other {
    use lang::int::u64;
    use elsewhere::max;

    pub fn f(a: u64, b: u64) -> u64 {
        let m = max(a, b);
        m - a
    }
}

pub fn g(a: u64, b: u64) -> u64 {
    max(a, b)
}

pub fn main() -> u8 { 0u8 }
