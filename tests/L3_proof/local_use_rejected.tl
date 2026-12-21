//! A `use` inside a function body was ignored, so the call took the other `f`.
#![oracle(check_err("local-use"))]

use lang::int::{u64, u8};

mod b {
    use lang::int::u64;
    pub fn f() -> (r: u64)
        ensures r == 2u64
    {
        2u64
    }
}

pub fn main() -> (code: u8)
    ensures code == 2u8
{
    use b::f;
    let x = f();
    u8::truncate(x)
}
