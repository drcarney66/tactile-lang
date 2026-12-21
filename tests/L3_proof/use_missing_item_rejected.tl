//! An import of a name its module does not have was accepted and then served as a type.
#![oracle(check_err("unknown-name"))]

use lang::int::{u64, u8};

mod a {
}

use a::Missing;

fn take(x: Missing) -> (r: u8)
    ensures r == 1u8
{
    1u8
}

pub fn main() -> (code: u8)
    ensures code == 1u8
{
    take(300u64)
}
