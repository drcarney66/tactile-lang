//! A bare call of a function that is not in scope bound by name to one of two candidates.
#![oracle(check_err("unknown-name"))]

use lang::int::{u64, u8};

mod a {
    use lang::int::u64;

    pub fn f() -> (r: u64)
        ensures r == 1u64
    {
        1u64
    }
}

mod b {
    use lang::int::u64;

    pub fn f() -> (r: u64)
        ensures r == 2u64
    {
        2u64
    }
}

pub fn main() -> (code: u8)
    ensures code == 1u8
{
    let r = f();
    u8::truncate(r)
}
