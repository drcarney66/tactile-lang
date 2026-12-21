//! L1_data: a type nested to the left of an arrow, through a generic struct. Lean refuses it.
#![oracle(unproved("non-positive occurrence of a recursive type"))]

use lang::int::u64;
use std::alloc::box::Box;

struct Sink<A> {
    f: ghost fn(A) -> u64,
}

struct Bad {
    val: u64,
    sink: Box<Sink<Bad>>,
}

fn val(t: &Bad) -> (r: u64)
    ensures r == t.val
{
    t.val
}
