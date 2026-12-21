#![oracle(unproved("proof failed for law `use_local_is_zero`"))]
//! H5: the let-bound closure `pick` shadows the global `pick`.
use lang::int::{u8, u64};

pub open(pub) ghost fn pick(a: u64) -> u64 { 0u64 }

pub open(pub) ghost fn use_local() -> u64 {
    let pick = |a: u64| -> u64 { 9u64 };
    pick(5u64)
}

pub law use_local_is_zero()
    ensures use_local() == 0u64
    by crush([use_local, pick]);

pub fn main() -> u8 { 0u8 }
