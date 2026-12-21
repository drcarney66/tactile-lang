//! A `cfg` value that is not one of the known ones is refused.  Read as false it removed
//! `guarded`, and the call went unchecked.
#![oracle(check_err("unknown-cfg"))]

use lang::int::{u64, u8};

#[cfg(target_arch = "x86-64")]
fn guarded(x: u64)
    requires x < 10u64
{
}

pub fn main() -> u8 {
    guarded(100u64);
    0u8
}
