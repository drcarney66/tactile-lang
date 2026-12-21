//! Recursion through a trait call in a generic function: `g` reaches `S::f`, which calls `g`.
#![oracle(check_err("undeclared-div"))]

use lang::int::{u64, u8};

pub trait Tr { fn f(x: u64) -> u64; }
pub struct S;
impl Tr for S {
    fn f(x: u64) -> u64 {
        let y: u64 = g::<S>(x);
        y
    }
}

pub fn g<T: Tr>(x: u64) -> u64 {
    let y: u64 = T::f(x);
    y
}

pub fn main() -> u8 {
    let r: u64 = g::<S>(0u64);
    u8::truncate(r)
}
