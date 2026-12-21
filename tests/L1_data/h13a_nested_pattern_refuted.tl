//! H13a negative oracle: a pattern nested in a struct pattern tests its value. With nested
//! patterns ignored, the first arm always ran and this false contract was proved.
#![oracle(refuted("pick.ensures"))]

use lang::int::u64;

struct P { a: u64, b: u64 }

fn pick(x: u64) -> (r: u64)
    ensures r == 2u64
{
    match (P { a: x, b: 7u64 }) {
        P { a: 0u64, b: _ } => 2u64,
        _ => 1u64,
    }
}
