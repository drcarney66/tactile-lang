//! A call through a type parameter carries the trait method's `div`, so `g` must declare it.
#![oracle(check_err("undeclared-div"))]

use lang::int::{u64, u8};

pub trait Tr { fn f(self) -> u64 with div; }
pub struct S;
impl Tr for S {
    fn f(self) -> u64 with div {
        while true {}
        0u64
    }
}

pub fn g<T: Tr>(x: T) -> u64 {
    let y: u64 = x.f();
    y
}

pub fn main() -> u8 {
    let r: u64 = g::<S>(S);
    u8::truncate(r)
}
