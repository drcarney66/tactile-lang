//! A `&mut` used as a `&` is a shared reference: a `&` local reads the value it borrows, and
//! re-pointing it writes nothing into that value. Such a local once stayed a mutable alias, so
//! re-pointing it wrote into the borrowed place, and wrong values were proved.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64, usize};

pub struct P { pub x: u64, pub y: u64 }

type R<'a> = &'a u64;

const B: u64 = 7u64;
const Q: P = P { x: 8u64, y: 9u64 };

fn scalar() -> (r: u64)
    ensures r == 343u64
{
    let mut a = 3u64;
    let b = 4u64;
    let mut s: &u64 = &mut a;
    let was = *s;
    s = &b;
    was * 100u64 + *s * 10u64 + a
}

fn field() -> (r: u64)
    ensures r == 712u64
{
    let mut p = P { x: 1u64, y: 2u64 };
    let mut s: &u64 = &mut p.x;
    s = &B;
    *s * 100u64 + p.x * 10u64 + p.y
}

fn record() -> (r: u64)
    ensures r == 128912u64
{
    let mut mine = P { x: 1u64, y: 2u64 };
    let mut view: &P = &mut mine;
    let was = view.x * 10u64 + view.y;
    view = &Q;
    was * 10000u64 + (view.x * 10u64 + view.y) * 100u64 + mine.x * 10u64 + mine.y
}

fn slice() -> (r: u64)
    ensures r == 52u64
{
    let mut a: [u64; 2] = [3u64, 5u64];
    let s: &[u64] = &mut a;
    s[1usize] * 10u64 + (a.len() as u64)
}

fn branch(c: bool) -> (r: u64)
    ensures (c ==> r == 43u64) && (!c ==> r == 33u64)
{
    let mut a = 3u64;
    let b = 4u64;
    let mut s: &u64 = &mut a;
    if c {
        s = &b;
    }
    *s * 10u64 + a
}

fn reborrowed(p: &mut u64) -> (r: u64)
    requires *p == 2u64
    ensures r == 27u64 && *p == 2u64
{
    let mut s: &u64 = &mut *p;
    let was = *s;
    s = &B;
    was * 10u64 + *s
}

fn named_type() -> (r: u64)
    ensures r == 73u64
{
    let mut a = 3u64;
    let mut s: R<'_> = &mut a;
    s = &B;
    *s * 10u64 + a
}

fn main() -> u8 {
    if scalar() != 343u64 { return 1u8; }
    if field() != 712u64 { return 2u8; }
    if record() != 128912u64 { return 3u8; }
    if slice() != 52u64 { return 4u8; }
    if branch(true) != 43u64 || branch(false) != 33u64 { return 5u8; }
    let mut n = 2u64;
    if reborrowed(&mut n) != 27u64 || n != 2u64 { return 6u8; }
    if named_type() != 73u64 { return 7u8; }
    0u8
}
