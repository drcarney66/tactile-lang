//! `r#N` is the name `N`: it cannot bind beside `const N` either.
#![oracle(check_err("shadows-constant"))]

use lang::int::{u64, u8};

const N: u64 = 7u64;

fn f(r#N: u64) -> (r: u64)
    ensures r == N
{
    N
}

pub fn main() -> (code: u8)
    ensures code == 7u8
{
    u8::truncate(f(3u64))
}
