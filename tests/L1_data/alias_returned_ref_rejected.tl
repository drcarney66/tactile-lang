//! A reference returned by a call borrows from its argument, which is then written.
#![oracle(check_err("borrow-conflict"))]

use lang::int::u32;

pub struct C { pub n: u32, pub m: u32 }

fn get(c: &C) -> (r: &u32)
    ensures *r == c.n
{
    &c.n
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    c.n = 1u32;
    let s = get(c);
    c.n = 5u32;
    *s
}
