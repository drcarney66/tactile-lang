//! A slice pattern tests the length: with `[_, _]` read as a wildcard, this false contract was
//! proved.
#![oracle(refuted("pair.ensures"))]

use lang::int::u64;

fn pair(s: &[u64]) -> (r: u64)
    ensures r == 1u64
{
    match s {
        [_, _] => 1u64,
        _ => 2u64,
    }
}
