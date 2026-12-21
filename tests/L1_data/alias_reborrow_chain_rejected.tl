//! Two arguments from one `&mut`, the second through a reborrow of the first.
#![oracle(check_err("aliased-mut-borrows"))]

use lang::int::u32;

pub struct C { pub n: u32, pub m: u32 }

/// Writes through `a`, then reads `b`: 1 if the two are disjoint, as the proof assumes.
fn wr(a: &mut u32, b: &mut u32) -> (out: u32)
    requires *b == 1u32
    ensures out == 1u32
{
    *a = 5u32;
    *b
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    let r = &mut c.n;
    let s = &mut *r;
    *s = 1u32;
    wr(s, r)
}
