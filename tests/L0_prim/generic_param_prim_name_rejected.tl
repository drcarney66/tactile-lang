//! A generic parameter named like a primitive is refused: the verifier read the primitive.
#![oracle(check_err("reserved-name"))]

use lang::int::{u64, u8};

fn pick<u8>(x: u8) -> u8 {
    x
}

pub fn main() -> (code: u8)
    ensures code == 44u8
{
    let v = pick(300u64);
    u8::truncate(v)
}
