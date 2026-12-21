//! H13a negative oracle: a literal pattern tests its value. With the pattern lowered to a wildcard,
//! the first arm always ran and this false contract was proved.
#![oracle(refuted("classify.ensures"))]

use lang::int::u64;

fn classify(x: u64) -> (r: u64)
    requires x > 1u64
    ensures r == 1u64
{
    match x {
        0u64 => 1u64,
        _ => 2u64,
    }
}
