//! More than one `&mut` parameter, and a return value beside them: the model returns a product.
//! `main` checks the same facts on the machine.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32};

pub struct Counter { pub n: u32, pub m: u32 }

pub open(pub) fn set_two(a: &mut u32, b: &mut u32)
    requires *a <= 100u32
    ensures *a == *old(a) + 1u32 && *b == *old(a)
{
    *b = *a;
    *a += 1u32;
}

pub open(pub) fn swap3(a: &mut u32, b: &mut bool, k: u32) -> (r: bool)
    ensures *a == k && *b == !*old(b) && r == *old(b)
{
    let was = *b;
    *a = k;
    *b = !was;
    was
}

pub open(pub) fn split(x: &mut u32) -> (a: u32, b: u32)
    requires *x <= 10u32
    ensures a == old(x) && b == *x && *x == old(x) + 1u32
{
    let w = *x;
    *x = w + 1u32;
    (w, *x)
}

/// A field and a local borrowed by the same call.
pub open(pub) fn both(k: u32) -> (r: u32)
    requires k <= 5u32
    ensures r <= 10u32
{
    let mut c = Counter { n: k, m: 3u32 };
    let mut y = 0u32;
    set_two(&mut y, &mut c.m);
    let mut flag = true;
    let was = swap3(&mut c.n, &mut flag, 4u32);
    if was && !flag && y == 1u32 && c.m == 0u32 && c.n == 4u32 { k + 1u32 } else { 0u32 }
}

pub open(pub) fn use_split() -> (r: u32)
    ensures r == 7u32
{
    let mut n = 3u32;
    let (a, b) = split(&mut n);
    a + b
}

pub law both_one() ensures both(1u32) == 2u32 by crush([both, set_two, swap3]);
pub law split_three() ensures use_split() == 7u32 by crush([use_split, split]);

pub fn main() -> u8 {
    if both(1u32) != 2u32 { return 1u8; }
    if use_split() != 7u32 { return 2u8; }
    let mut a = 100u32;
    let mut b = 0u32;
    set_two(&mut a, &mut b);
    if a != 101u32 || b != 100u32 { return 3u8; }
    let mut n = 9u32;
    let mut f = false;
    let was = swap3(&mut n, &mut f, 2u32);
    if was || !f || n != 2u32 { return 4u8; }
    let mut x = 10u32;
    let (p, q) = split(&mut x);
    if p != 10u32 || q != 11u32 || x != 11u32 { return 5u8; }
    0u8
}
