//! One pattern binding a name twice is refused.
#![oracle(check_err("duplicate-binding"))]

use lang::int::{u64, u8};

pub fn main() -> (code: u8)
    ensures code == 2u8
{
    let (a, a) = (1u64, 2u64);
    u8::truncate(a)
}
