//! Front-end negative oracle: struct literal fields are stored by name. Stored in the order
//! written, `p.a` was 1 and this false contract was proved.
#![oracle(refuted("first_written.ensures"))]

use lang::int::u64;

struct P { a: u64, b: u64 }

fn first_written() -> (r: u64)
    ensures r == 1u64
{
    let p = P { b: 1u64, a: 2u64 };
    p.a
}
