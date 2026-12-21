//! `&mut` places that cannot overlap stay accepted: sibling fields, through a local or a reference
//! argument, and a value read out of a place before the call that borrows it.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32};

pub struct C { pub n: u32, pub m: u32 }

fn set(a: &mut u32, b: &mut u32)
    ensures *a == 5u32 && *b == 6u32
{
    *a = 5u32;
    *b = 6u32;
}

fn put(a: &mut u32, v: u32)
    ensures *a == v
{
    *a = v;
}

fn copy_from(a: &mut u32, b: &u32)
    ensures *a == *b
{
    *a = *b;
}

fn get(c: &C) -> (r: &u32)
    ensures *r == c.n
{
    &c.n
}

pub fn f(c: &mut C)
    ensures c.n == 7u32 && c.m == 7u32
{
    let r = &mut c.n;
    put(r, c.m);
    put(&mut c.n, 7u32);
    let s = get(c);
    let v = *s;
    c.m = v;
    copy_from(&mut c.n, &c.m);
    let mut x = 0u32;
    let mut y = 0u32;
    set(&mut x, &mut y);
}

fn main() -> u8 {
    let mut c = C { n: 0u32, m: 0u32 };
    f(&mut c);
    if c.n == 7u32 && c.m == 7u32 { 0u8 } else { 1u8 }
}
