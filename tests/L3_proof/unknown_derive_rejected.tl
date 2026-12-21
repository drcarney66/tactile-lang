//! A derive of a name nothing provides would be dropped.
#![oracle(check_err("unknown-derive"))]

use lang::int::{u64, u8};

#[derive(Nonexistent)]
struct S {
    a: u64,
}

pub fn main() -> (code: u8)
    ensures code == 1u8
{
    1u8
}
