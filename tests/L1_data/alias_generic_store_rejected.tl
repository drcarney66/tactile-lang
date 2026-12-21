//! A generic callee only holds a reference once instantiated, so the call tracks what it can store.
#![oracle(check_err("borrow-conflict"))]

use lang::int::u32;
use lang::option::Option;

pub struct C { pub n: u32, pub m: u32 }

fn put<T>(slot: &mut Option<T>, v: T) {
    *slot = Option::Some(v);
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    c.n = 1u32;
    let mut s: Option<&u32> = Option::None;
    put(&mut s, &c.n);
    c.n = 5u32;
    match s {
        Option::Some(r) => *r,
        Option::None => 1u32,
    }
}
