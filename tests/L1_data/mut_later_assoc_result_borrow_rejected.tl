//! So does an associated-type `&` result of an impl declared later.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub trait Peek { type Out; fn peek(s: &S) -> Self::Out; }
pub struct A;

fn poke() -> u64 {
    let mut v = S { n: 1u64 };
    let r = A::peek(&v);
    v.n = 2u64;
    *r
}

impl Peek for A { type Out = &u64; fn peek(s: &S) -> &u64 { &s.n } }

pub fn main() -> u8 {
    if poke() == 1u64 { 0u8 } else { 1u8 }
}
