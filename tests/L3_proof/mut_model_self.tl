//! Contracts over `&mut self` and `&mut` struct fields, with a return value beside the new state.
//! `main` checks the same facts on the machine.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32};

pub struct Inner { pub n: u32 }
pub struct Outer { pub a: Inner, pub b: u32 }
pub struct Counter { pub n: u32, pub m: u32 }

pub open(pub) fn inc(x: &mut u32)
    requires *x <= 10u32
    ensures *x == *old(x) + 1u32
{
    *x += 1u32;
}

impl Counter {
    pub open(pub) fn bump(&mut self) -> (r: u32)
        requires self.n <= 9u32
        ensures self.n == old(self).n + 1u32 && r == self.n && self.m == old(self).m
    {
        self.n += 1u32;
        self.n
    }
}

impl Outer {
    /// A field of `self` passed on as `&mut`.
    pub open(pub) fn bump(&mut self)
        requires self.a.n <= 10u32
        ensures self.a.n == old(self).a.n + 1u32 && self.b == old(self).b
    {
        inc(&mut self.a.n);
    }
}

pub open(pub) fn pick(x: &mut u32, c: bool) -> (r: bool)
    ensures r == c && (c ==> *x == 0u32) && (!c ==> *x == *old(x))
{
    if c {
        *x = 0u32;
        return true;
    }
    false
}

pub open(pub) fn run() -> (r: u32)
    ensures r == 3u32
{
    let mut o = Outer { a: Inner { n: 1u32 }, b: 7u32 };
    o.bump();
    o.bump();
    let mut z = o.a.n;
    if pick(&mut z, false) { 0u32 } else { z }
}

pub open(pub) fn count(k: u32) -> (r: u32)
    requires k <= 5u32
    ensures r <= 10u32
{
    let mut c = Counter { n: k, m: 3u32 };
    let x = c.bump();
    let y = c.bump();
    if c.m == 3u32 && x < y { y } else { 0u32 }
}

pub law run_is_three() ensures run() == 3u32 by crush([run, bump, pick, inc]);
pub law counted() ensures count(1u32) == 3u32 by crush([count, bump]);

pub fn main() -> u8 {
    if run() != 3u32 { return 1u8; }
    if count(1u32) != 3u32 { return 2u8; }
    let mut o = Outer { a: Inner { n: 10u32 }, b: 7u32 };
    o.bump();
    if o.a.n != 11u32 || o.b != 7u32 { return 3u8; }
    let mut c = Counter { n: 9u32, m: 1u32 };
    let r = c.bump();
    if r != 10u32 || c.n != 10u32 || c.m != 1u32 { return 4u8; }
    let mut z = 8u32;
    if pick(&mut z, false) || z != 8u32 { return 5u8; }
    if !pick(&mut z, true) || z != 0u32 { return 6u8; }
    0u8
}
