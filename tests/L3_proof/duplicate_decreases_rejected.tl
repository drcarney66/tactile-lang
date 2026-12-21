//! Only the last `decreases` was checked: the first one here does not decrease.
#![oracle(check_err("duplicate-clause"))]

use lang::int::{u64, u8};

pub fn main() -> (code: u8)
    ensures code == 3u8
{
    let mut i = 0u64;
    while i < 3u64
        invariant i <= 3u64
        decreases i
        decreases 3u64 - i
    {
        i += 1u64;
    }
    u8::truncate(i)
}
