//! A struct named like a primitive: a use of the name could mean either, so it is refused.
#![oracle(check_err("reserved-name"))]

use lang::int::{u64, u8};

struct u32 {
    a: u64,
}

fn mk() -> u32 {
    u32 { a: 5u64 }
}

pub fn main() -> (code: u8)
    ensures code == 5u8
{
    let v = mk();
    u8::truncate(v.a)
}
