//! A constant is compiled by the C back end too, which compares these as `i32`s: `N` ran to false
//! while its proof said true.
#![oracle(rejected)]

use lang::int::{u8, u64};

const N: bool = 1000000000 < 5000000000u64;

fn go() -> u64 {
    if N { 5000000000u64 } else { 0u64 }
}

pub fn main() -> u8 { if go() == 5000000000u64 { 0u8 } else { 1u8 } }
