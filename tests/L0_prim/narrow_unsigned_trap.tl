//! A checked narrow from `u64` into `i64` traps when the value has the top bit set: the verified
//! back end once left 64-bit targets unchecked and reinterpreted the bits.
#![oracle(pass)]
#![run(133)]

use lang::int::{u8, u64, i64};

pub fn to_signed(x: u64) -> i64 with trap {
    i64::narrow(x)
}

pub fn main() -> u8 with trap {
    let v = to_signed(0xffff_ffff_ffff_ffffu64);
    if v == 0i64.wrapping_sub(1i64) { 42u8 } else { 0u8 }
}
