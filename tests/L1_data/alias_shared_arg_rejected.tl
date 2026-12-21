//! A `&` argument over the place another argument borrows as `&mut`. Spellings of one field used\n//! to compare as different fields, so this passed and returned 5.
#![oracle(check_err("borrow-conflict"))]

use lang::int::u32;

pub struct C { pub n: u32, pub m: u32 }

fn rd(a: &mut u32, b: &u32) -> (out: u32)
    requires *b == 1u32
    ensures out == 1u32
{
    *a = 5u32;
    *b
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    c.n = 1u32;
    rd(&mut c.n, &c.n)
}
