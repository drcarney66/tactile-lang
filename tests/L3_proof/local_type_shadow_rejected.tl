//! A type declared in a body was not resolved, so the module's type was checked instead: here a
//! `u64` field where the body declares a `u8`.
#![oracle(unproved("is not resolved"))]

use lang::int::{u8, u64};

struct S {
    x: u64,
}

fn f() -> (r: u64)
    ensures r == 256u64
{
    struct S {
        x: u8,
    }
    let s = S { x: 256u64 };
    s.x
}
