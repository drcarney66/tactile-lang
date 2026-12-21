//! A constant declared in a body was not resolved, so the module's constant was read instead.
#![oracle(unproved("is not resolved"))]

use lang::int::u64;

const C: u64 = 2u64;

fn f() -> (r: u64)
    ensures r == 2u64
{
    const C: u64 = 1u64;
    C
}
