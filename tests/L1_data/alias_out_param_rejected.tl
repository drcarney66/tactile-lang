//! A callee may not store a borrow of one parameter into another it gets by `&mut`: callers
//! would not see it. Here the source is then written.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::u32;
use lang::option::Option;

pub struct C { pub n: u32, pub m: u32 }

fn stash(slot: &mut Option<&C>, c: &C)
    ensures match *slot { Option::Some(r) => r.n == c.n, Option::None => false }
{
    *slot = Option::Some(c);
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    c.n = 1u32;
    let mut s: Option<&C> = Option::None;
    stash(&mut s, c);
    c.n = 5u32;
    match s {
        Option::Some(r) => r.n,
        Option::None => 1u32,
    }
}
