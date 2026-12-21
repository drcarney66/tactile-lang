//! A parameter named like a constant: the verifier read the constant, the program the parameter.
#![oracle(check_err("shadows-constant"))]

use lang::int::{u64, u8};

const N: u64 = 7u64;

fn f(N: u64) -> (r: u64)
    ensures r == N
{
    N
}

pub fn main() -> (code: u8)
    ensures code == 7u8
{
    u8::truncate(f(3u64))
}
