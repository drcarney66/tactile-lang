//! Callers of `&mut` functions that build signed, `char` or `str` fields: the functional model
//! writes those values as `Nat`, which its field types reject, so these get no model and the walk
//! proves them. The kernel must never see the ill-typed term.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64, i64};

pub struct S { pub x: u64, pub t: i64 }
pub struct C { pub x: u64, pub t: char }
pub struct N { pub x: u64, pub t: &'static str }

pub open(pub) fn keep(x: &mut u64)
    ensures *x == *old(x)
{
}

pub open(pub) fn touch(s: &mut S)
    ensures s.x == old(s).x
{
    s.t = 5i64;
}

pub open(pub) fn signed(a: u64) -> (r: u64)
    requires a <= 32u64
    ensures r <= 32u64
{
    let mut s: S = S { x: a, t: 3i64 };
    touch(&mut s);
    s.x
}

pub open(pub) fn chars(a: u64) -> (r: u64)
    requires a <= 32u64
    ensures r <= 32u64
{
    let c = C { x: a, t: 'a' };
    let mut v = c.x;
    keep(&mut v);
    v
}

pub open(pub) fn strs(a: u64) -> (r: u64)
    requires a <= 32u64
    ensures r <= 32u64
{
    let n = N { x: a, t: "ab" };
    let mut v = n.x;
    keep(&mut v);
    v
}

pub fn main() -> u8 {
    if signed(3u64) != 3u64 || chars(4u64) != 4u64 || strs(5u64) != 5u64 { return 1u8; }
    0u8
}
