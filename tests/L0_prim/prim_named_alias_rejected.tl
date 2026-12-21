//! An alias named like a primitive. The type checker read `u32` as the alias and the verifier as
//! the primitive, so a false contract was proven from the wrong range.
#![oracle(check_err("reserved-name"))]

use lang::int::{u64, u8};

type u32 = u64;

struct S {
    a: u32,
}

fn f(s: S) -> (r: u8)
    ensures r == 0u8
{
    if s.a <= 4294967295u64 { 0u8 } else { 1u8 }
}

pub fn main() -> (code: u8)
    ensures code == 0u8
{
    f(S { a: 4294967296u64 })
}
