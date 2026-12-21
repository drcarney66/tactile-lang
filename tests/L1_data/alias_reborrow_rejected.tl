//! A `&mut` held in a local is the same place as the field it borrows. This passed, and returned 5.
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
    *r = 1u32;
    wr(r, &mut c.n)
}
