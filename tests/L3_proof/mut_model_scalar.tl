//! Contracts of functions that change a `&mut` scalar are proved from their functional model, and
//! a caller reads the new value back. `main` checks the same facts on the machine.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32};

pub open(pub) fn inc(x: &mut u32)
    requires *x <= 10u32
    ensures *x == *old(x) + 1u32
{
    *x += 1u32;
}

/// The `&mut` passed on.
pub open(pub) fn through(x: &mut u32)
    requires *x <= 10u32
    ensures *x == *old(x) + 1u32
{
    inc(x);
}

/// An early return keeps the value.
pub open(pub) fn maybe(x: &mut u32, c: bool)
    requires *x <= 10u32
    ensures *x >= *old(x)
{
    if !c {
        return;
    }
    *x += 1u32;
}

pub open(pub) fn clamp(x: &mut u32)
    ensures *x <= 7u32
{
    if *x > 7u32 {
        *x = 7u32;
    }
}

pub open(pub) fn use_all(a: u32) -> (r: u32)
    requires a <= 5u32
    ensures r <= 7u32
{
    let mut x = a;
    through(&mut x);
    maybe(&mut x, true);
    clamp(&mut x);
    x
}

pub law five() ensures use_all(5u32) == 7u32 by crush([use_all, through, inc, maybe, clamp]);
pub law zero() ensures use_all(0u32) == 2u32 by crush([use_all, through, inc, maybe, clamp]);

pub fn main() -> u8 {
    let mut a = 10u32;
    inc(&mut a);
    if a != 11u32 { return 1u8; }
    let mut b = 4u32;
    through(&mut b);
    if b != 5u32 { return 2u8; }
    let mut c = 3u32;
    maybe(&mut c, false);
    if c != 3u32 { return 3u8; }
    let mut d = 3u32;
    maybe(&mut d, true);
    if d != 4u32 { return 4u8; }
    let mut e = 100u32;
    clamp(&mut e);
    if e != 7u32 { return 5u8; }
    if use_all(5u32) != 7u32 { return 6u8; }
    if use_all(0u32) != 2u32 { return 7u8; }
    0u8
}
