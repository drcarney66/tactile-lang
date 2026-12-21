//! H13a negative oracle: a guard that fails falls through to the next arm.
#![oracle(refuted("pick.ensures"))]

use lang::int::u64;

fn pick(x: u64) -> (r: u64)
    ensures r == 2u64
{
    match x {
        n if n > 5u64 => 2u64,
        _ => 1u64,
    }
}
