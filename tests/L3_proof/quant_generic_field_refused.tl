//! A quantified struct's field takes the range of its own type argument, not another field's.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{u8, u16, u64};

pub struct Pair<X, Y> { pub x: X, pub y: Y }
pub struct Outer<A> { pub p: Pair<A, u8> }

pub fn f() -> (r: u8)
    ensures forall o: Outer<u16> { o.p.x <= 255u16 }
{
    0u8
}

pub fn main() -> u8 { 0u8 }
