//! H13c negative oracle: a `defer` in a loop body runs on every iteration.
#![oracle(refuted("counted.ensures"))]

use lang::int::u64;

fn counted() -> (r: u64)
    ensures r == 1u64
{
    let mut x = 1u64;
    let mut i = 0u64;
    while i < 3u64
        invariant x == 1u64
        decreases 3u64 - i
    {
        defer { x = x + 1u64; }
        i = i + 1u64;
    }
    x
}
