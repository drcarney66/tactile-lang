//! A glob import of one library does not make every unknown type name acceptable.
#![oracle(check_err("unknown-type"))]

use lang::int::*;

fn narrow(x: Typo) -> (r: u8)
{
    x
}

pub fn main() -> (code: u8)
    ensures code == 44u8
{
    let v = narrow(300u64);
    let w = v as u64;
    assert(w <= 255u64);
    u8::truncate(w)
}
