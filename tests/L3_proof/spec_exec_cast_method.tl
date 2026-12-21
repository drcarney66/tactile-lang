//! A cast of an integer method result truncates like any other cast: `u64::MAX as u8` is 255.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{u8, u64, i64};

pub fn f(x: i64) -> (r: u64)
    requires x.cast_unsigned() == 18446744073709551615u64
    ensures (x.cast_unsigned() as u8) as u64 == 18446744073709551615u64 && r == 0u64
{ 0u64 }

pub fn main() -> u8 { 0u8 }
