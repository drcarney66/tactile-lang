//! `dec(0)` never returns, so it does not return 0. The model gave it the value 0, so `claim`
//! could return 0 against this clause.
#![oracle(rejected)]

use lang::int::u64;

pub fn dec(n: u64) -> u64 with trap { n - 1u64 }

pub fn claim() -> (r: u64)
    ensures !(dec(0u64) returns 0u64) ==> r == 1u64
{
    0u64
}

pub fn main() -> u8 { 0u8 }
