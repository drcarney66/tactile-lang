//! `@` may bind a value twice where only one binding owns it: `Copy` parts, or a shared
//! reference.
#![oracle(pass)]

use lang::int::{u8, u64};

struct P { a: u64, b: u64 }

fn f(p: P) -> (r: u64)
    ensures r == p.a
{
    match p { x @ P { a, b: _ } => a }
}

fn g(p: &P) -> (r: u64)
    ensures r == p.a
{
    match p { x @ y => x.a }
}

pub fn main() -> u8 { 0u8 }
