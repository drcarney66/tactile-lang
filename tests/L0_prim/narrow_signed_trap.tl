//! A checked narrow from a signed source traps on a negative value, including into a 64-bit
//! unsigned target: the verified back end once ignored the source's signedness and returned it.
#![oracle(pass)]
#![run(133)]

use lang::int::{u8, u64, i64};

pub fn to_unsigned(x: i64) -> u64 with trap {
    u64::narrow(x)
}

pub fn main() -> u8 with trap {
    let v = to_unsigned(0i64.wrapping_sub(1i64));
    if v == 0xffff_ffff_ffff_ffffu64 { 42u8 } else { 0u8 }
}
