//! `linear` on a trait was accepted and ignored.
#![oracle(check_err("misplaced-modifier"))]

use lang::int::u8;

linear trait Token {
    fn id(&self) -> u8;
}

pub fn main() -> (code: u8)
    ensures code == 0u8
{
    0u8
}
