//! A whole struct and, through a local `&mut`, one of its fields.
#![oracle(check_err("aliased-mut-borrows"))]

use lang::int::u32;

pub struct C { pub n: u32, pub m: u32 }

fn wr_s(a: &mut C, b: &mut u32) -> (out: u32)
    requires *b == 1u32
    ensures out == 1u32
{
    a.n = 5u32;
    *b
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    let r = &mut c.n;
    *r = 1u32;
    wr_s(c, r)
}
