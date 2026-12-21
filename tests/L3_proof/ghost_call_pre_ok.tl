//! Ghost fns without `ensures` whose calls all meet their preconditions.
#![oracle(pass)]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{
    x
}

ghost fn body_ok(y: u64) -> u64
    requires y < 5u64
{
    small(y)
}

ghost fn requires_ok(y: u64) -> u64
    requires y < 10u64
    requires small(y) == y
{
    y
}

ghost fn decreases_ok(n: u64) -> u64
    requires n < 10u64
    decreases small(n)
{
    n
}

ghost fn generic_ok<T>(t: T, y: u64) -> u64
    requires y < 10u64
    requires small(y) == y
{
    y
}

pub fn main() -> u8 { 0u8 }
