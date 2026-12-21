//! Imports that only name each other bound nothing, yet the name served as a type and a call.
#![oracle(check_err("unknown-name"))]

use lang::int::u8;

mod a {
    pub use super::b::X;
}

mod b {
    pub use super::a::X;
}

use a::X;

fn take(x: X) -> (r: u8)
    ensures r == 1u8
{
    1u8
}

pub fn main() -> (code: u8)
    ensures code == 1u8
{
    take(X())
}
