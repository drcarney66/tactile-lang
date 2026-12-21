//! So does the result of a generic path call.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Peek { type Out; fn peek(s: &S) -> Self::Out; }
pub struct A;
impl Peek for A { type Out = &u64; fn peek(s: &S) -> &u64 { &s.n } }

fn poke<P: Peek>() {
    let mut v = S { n: 1u64 };
    let r = P::peek(&v);
    v.n = 2u64;
    let w = r;
}

pub fn main() -> u8 {
    poke::<A>();
    0u8
}
