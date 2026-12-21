//! A write through a `&mut` local while a `&` of the same field is still in use.
#![oracle(check_err("borrow-conflict"))]

use lang::int::u32;

pub struct C { pub n: u32, pub m: u32 }

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    let r = &mut c.n;
    *r = 1u32;
    let s = &c.n;
    *r = 5u32;
    *s
}
