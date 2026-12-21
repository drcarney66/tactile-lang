//! Kernels evaluate `x + n`, `x - n` and `x * n` over an unknown `x` by walking `n` successors, and
//! comparing a struct with a model result made them do so: `x.wrapping_sub(y)` was written
//! `(x + 2^64 - y) % 2^64`, and hung. The modulus is now on the left of the sum. A `&mut` path with
//! a big constant in arithmetic gets no model, so the walk proves it, as before models.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32, u64};

pub const PRIME: u64 = 1099511628211u64;

pub struct P { pub x: u64, pub y: u64 }

#[derive(Copy, Clone)]
pub struct Q { pub x: u64, pub y: u64 }

pub open(pub) fn flip(p: &mut P, k: u64)
    ensures p.x == old(p).x
{
    p.y = k.wrapping_sub(p.y);
}

pub open(pub) fn turn(a: u64) -> (r: u64)
    requires a <= 32u64
    ensures r <= 32u64
{
    let mut s: P = P { x: a, y: 1u64 };
    flip(&mut s, 274u64);
    s.x
}

pub open(pub) fn pure_flip(q: Q, k: u64) -> (r: Q)
    ensures r.x == q.x
{
    Q { x: q.x, y: k.wrapping_sub(q.y) }
}

pub open(pub) fn pure_turn(a: u64) -> (r: u64)
    requires a <= 32u64
    ensures r <= 32u64
{
    let s = pure_flip(Q { x: a, y: 1u64 }, 274u64);
    s.x
}

pub open(pub) fn scramble(x: u64) -> (r: u64)
{
    x.wrapping_mul(PRIME).wrapping_add(11400714819323198485u64)
}

/// A big constant in a pure callee.
pub open(pub) fn mix(p: &mut P, b: u64)
    ensures p.x == old(p).x
{
    p.y = scramble(p.y ^ b);
}

pub open(pub) fn scale(p: &mut P)
    ensures p.x == old(p).x
{
    p.y = p.y.wrapping_shl(40u32);
}

pub open(pub) fn far(p: &mut P)
    requires p.y <= 10u64
    ensures p.x == old(p).x
{
    p.y = (p.y + 1000000000u64) * 2u64;
}

pub open(pub) fn spread(a: u64) -> (r: u64)
    requires a <= 32u64
    ensures r <= 32u64
{
    let mut s: P = P { x: a, y: 1u64 };
    far(&mut s);
    mix(&mut s, 7u64);
    scale(&mut s);
    s.x
}

pub fn main() -> u8 {
    if turn(3u64) != 3u64 || pure_turn(32u64) != 32u64 || spread(5u64) != 5u64 { return 1u8; }
    let mut s: P = P { x: 9u64, y: 5u64 };
    flip(&mut s, 3u64);
    if s.x != 9u64 || s.y != 18446744073709551614u64 { return 2u8; }
    let mut f: P = P { x: 4u64, y: 10u64 };
    far(&mut f);
    if f.x != 4u64 || f.y != 2000000020u64 { return 3u8; }
    let mut t: P = P { x: 9u64, y: 1u64 };
    scale(&mut t);
    if t.x != 9u64 || t.y != 1099511627776u64 { return 4u8; }
    0u8
}
