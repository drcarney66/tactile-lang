//! H13c negative oracle: a `defer` block runs when its scope exits. With the block deleted from
//! Core0, this false contract was proved.
#![oracle(refuted("deferred.ensures"))]

use lang::int::u64;

fn deferred() -> (r: u64)
    ensures r == 1u64
{
    let mut x = 1u64;
    {
        defer { x = 2u64; }
    }
    x
}
