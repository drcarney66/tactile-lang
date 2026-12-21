//! Only `derive` makes a type `Copy`: `#[allow(Copy)]` left the back ends moving a value the type
//! checker had let be used again.
#![oracle(check_err("use-after-move"))]

use lang::int::{u64, u8};

#[allow(Copy)]
struct P {
    a: u64,
    b: u64,
    c: u64,
}

pub fn main() -> (code: u8)
    ensures code == 1u8
{
    let mut p = P { a: 1u64, b: 2u64, c: 3u64 };
    let q = p;
    p.a = 5u64;
    u8::truncate(q.a)
}
