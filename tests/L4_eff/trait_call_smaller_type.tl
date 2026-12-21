//! A generic impl calling the same method on a part of `Self` ends: the type gets smaller.
#![oracle(pass)]
#![run(3)]

use lang::int::{u64, u8};

pub trait Tr { fn f(self) -> u64; }
pub struct S;
impl Tr for S {
    fn f(self) -> u64 { 3u64 }
}
pub struct W<T> { pub x: T }
impl<T: Tr> Tr for W<T> {
    fn f(self) -> u64 {
        let y: u64 = self.x.f();
        y
    }
}

pub fn g<T: Tr>(x: T) -> u64 {
    let y: u64 = x.f();
    y
}

pub fn main() -> u8 {
    let r: u64 = g::<W<W<S>>>(W { x: W { x: S } });
    u8::truncate(r)
}
