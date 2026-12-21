//! H13a negative oracle: a guard on a payload binding is part of the arm's test. With the guard
//! dropped, this false contract was proved.
#![oracle(unproved("pick"))]

use lang::int::u64;
use lang::option::Option;

fn pick(x: u64) -> (r: u64)
    ensures r == 2u64
{
    match Option::Some(x) {
        Option::Some(n) if n > 5u64 => 2u64,
        _ => 1u64,
    }
}
