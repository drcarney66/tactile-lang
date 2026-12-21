//! A function with a precondition, declared in a dependency crate.

use lang::int::u64;

pub fn need_big(x: u64) -> u64
    requires x > 5u64
{
    x - 6u64
}
