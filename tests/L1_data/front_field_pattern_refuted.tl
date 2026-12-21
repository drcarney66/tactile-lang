//! Front-end negative oracle: struct pattern fields bind by name. Bound by position, `x` took the
//! first field and this false contract was proved.
#![oracle(refuted("second.ensures"))]

use lang::int::u64;

struct P { a: u64, b: u64 }

fn second() -> (r: u64)
    ensures r == 1u64
{
    let p = P { a: 1u64, b: 2u64 };
    let P { b: x, a: _ } = p;
    x
}
