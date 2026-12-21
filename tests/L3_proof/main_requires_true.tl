//! The control of `main_requires_false`: a `requires` of `main` that holds from nothing.
#![oracle(pass)]

use lang::int::u8;

pub fn main() -> (code: u8)
    requires 1u8 + 1u8 == 2u8
    ensures code == 0u8
{
    0u8
}
