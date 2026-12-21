//! A function declared in a body was not resolved, so a call of it took the module function's
//! contract of the same name instead.
#![oracle(unproved("is not resolved"))]

use lang::int::u64;

mod m {
    use lang::int::u64;
    pub fn g() -> (v: u64)
        ensures v == 2u64
    {
        2u64
    }
}

fn f() -> (r: u64)
    ensures r == 2u64
{
    fn g() -> u64 {
        1u64
    }
    g()
}
