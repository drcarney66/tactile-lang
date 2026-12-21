//! Two parameters of one name: `requires` spoke of one while the caller's argument filled both.
#![oracle(check_err("duplicate-binding"))]

use lang::int::{u64, u8};

fn pick(x: u64, x: u64) -> (r: u64)
    requires x < 10u64
    ensures r < 10u64
{
    x
}

pub fn main() -> (code: u8)
{
    let r = pick(20u64, 2u64);
    u8::truncate(r)
}
