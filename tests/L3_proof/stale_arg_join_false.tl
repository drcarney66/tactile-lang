//! An argument writes the `&mut` receiver after two joins. Each block numbers its parameters anew,
//! so comparing operands missed the write and the callee got the stale receiver.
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

pub open(pub) fn run(s: &mut S, c: bool)
    requires s.m == 0u64 && c
    ensures s.m == 0u64
{
    let _z = if c { 1u64 } else { 2u64 };
    s.put(if c { s.one() } else { 5u64 });
}

pub fn main() -> u8 {
    let mut s = S { n: 0u64, m: 0u64 };
    run(&mut s, true);
    if s.m == 0u64 { 0u8 } else { 1u8 }
}
