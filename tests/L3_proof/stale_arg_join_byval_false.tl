//! As `stale_arg_join_false`, with the receiver a local of the caller.
#![oracle(unproved("proof failed for law `run_safe_post_"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64, pub m: u64 }

impl S {
    pub open(pub) fn one(&mut self) -> (r: u64)
        ensures self.m == 1u64 && self.n == old(self).n && r == 5u64
    {
        self.m = 1u64;
        5u64
    }

    pub open(pub) fn put(&mut self, v: u64)
        ensures self.n == v && self.m == old(self).m
    {
        self.n = v;
    }
}

pub open(pub) fn run(t: S, c: bool) -> (r: u64)
    requires t.m == 0u64 && c
    ensures r == 0u64
{
    let mut s = t;
    let _z = if c { 1u64 } else { 2u64 };
    s.put(if c { s.one() } else { 5u64 });
    s.m
}

pub fn main() -> u8 {
    if run(S { n: 0u64, m: 0u64 }, true) == 0u64 { 0u8 } else { 1u8 }
}
