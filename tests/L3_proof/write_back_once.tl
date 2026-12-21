//! A `&mut` method on a temporary runs the call that made it once, a call argument that joins
//! control flow without writing the receiver keeps the receiver's value, and elements passed by
//! `&mut` are written back at the index they were borrowed at.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64};

pub struct P { pub a: u64 }

impl P {
    pub open(pub) fn set(&mut self, v: u64)
        ensures self.a == v
    {
        self.a = v;
    }

    pub open(pub) fn keep(&mut self, v: u64)
        ensures self.a == old(self).a
    {
    }
}

pub open(pub) fn mk(c: &mut u64) -> (r: P)
    requires *c < 10u64
    ensures r.a == 0u64 && *c == *old(c) + 1u64
{
    *c += 1u64;
    P { a: 0u64 }
}

pub open(pub) fn once() -> (r: u64)
    ensures r == 1u64
{
    let mut c = 0u64;
    mk(&mut c).set(7u64);
    c
}

pub open(pub) fn joined(c: bool) -> (r: u64)
    ensures r == 3u64
{
    let mut p = P { a: 3u64 };
    let _z = if c { 1u64 } else { 2u64 };
    p.keep(if c { 3u64 } else { 4u64 });
    p.a
}

pub fn bump(x: &mut u64) {
    *x = x.wrapping_add(1u64);
}

/// Elements borrowed with indexes that nothing writes before the copy back.
pub fn elements() -> u64 with trap {
    let mut a = [1u64, 2u64];
    let mut i = 1usize;
    bump(&mut a[i]);
    i = 0usize;
    bump(&mut a[i]);
    bump(&mut a[a.len() - 1usize]);
    a[0usize] * 10u64 + a[1usize]
}

pub fn main() -> u8 with trap {
    if once() == 1u64 && joined(true) == 3u64 && elements() == 24u64 { 0u8 } else { 1u8 }
}
