#![oracle(unproved("cannot be bound"))]
//! H5: a `#[kernel]` spec declared inside a function body is not an item that can be resolved,
//! so the crate is refused.

use lang::int::u64;

pub fn outer(p: u64) -> u64 {
    #[kernel("CertTestSpec.min2")]
    ghost fn local_min2(a: u64, b: u64) -> u64;
    fn keep(a: u64) -> (r: u64)
        ensures r == local_min2(a, a)
    {
        a
    }
    keep(p)
}
