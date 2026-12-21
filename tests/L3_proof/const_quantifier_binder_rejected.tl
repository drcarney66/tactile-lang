//! A quantified variable named like a constant would be read as the constant.
#![oracle(check_err("shadows-constant"))]

use lang::int::{u64, u8};

const N: u64 = 7u64;

fn f() -> (r: u64)
    ensures forall N: u64 { N < 8u64 ==> r == N }
{
    7u64
}

pub fn main() -> (code: u8)
    ensures code == 7u8
{
    u8::truncate(f())
}
