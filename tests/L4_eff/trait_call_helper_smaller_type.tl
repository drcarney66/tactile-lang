//! A trait-call cycle through helpers that get the caller's own type parameters, written or
//! inferred, still ends: each trait call is on a part of the type.
#![oracle(pass)]
#![run(3)]

use lang::int::{u64, u8};

pub trait Tr { fn f(&self) -> u64; }
pub struct S;
impl Tr for S {
    fn f(&self) -> u64 { 3u64 }
}
pub struct W<T> { pub x: T }
impl<T: Tr> Tr for W<T> {
    fn f(&self) -> u64 {
        let a: u64 = inner::<T>(self);
        a
    }
}

pub fn inner<U: Tr>(w: &W<U>) -> u64 {
    let y: u64 = leaf(w);
    y
}

pub fn leaf<U: Tr>(w: &W<U>) -> u64 {
    let y: u64 = w.x.f();
    y
}

pub fn main() -> u8 {
    let w: W<W<S>> = W { x: W { x: S } };
    let r: u64 = inner(&w);
    u8::truncate(r)
}
