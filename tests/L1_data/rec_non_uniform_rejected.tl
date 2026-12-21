//! L1_data: a generic type containing itself at another argument. Lean refuses the non-uniform
//! parameter; the model must not read `Node<u64>` as `Node<A>`.
#![oracle(unproved("non-uniform parameter in a recursive type"))]

use lang::int::u64;
use lang::option::Option;
use std::alloc::box::Box;

struct Node<A> {
    v: A,
    n: u64,
    next: Option<Box<Node<u64>>>,
}

fn val(t: &Node<bool>) -> (r: u64)
    ensures r == t.n
{
    t.n
}
