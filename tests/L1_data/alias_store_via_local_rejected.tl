//! A borrow stored through a `&mut` local reaches the local it borrows, and the source is then
//! written.
#![oracle(check_err("borrow-conflict"))]

use lang::int::u32;
use lang::option::Option;
pub struct C { pub n: u32, pub m: u32 }
pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    c.n = 1u32;
    let mut s: Option<&u32> = Option::None;
    let r = &mut s;
    *r = Option::Some(&c.n);
    c.n = 5u32;
    match s { Option::Some(x) => *x, Option::None => 1u32 }
}
