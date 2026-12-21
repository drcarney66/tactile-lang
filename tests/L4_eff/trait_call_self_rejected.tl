//! A call on a smaller type does not excuse the plain self call beside it: `W::f` never returns.
#![oracle(check_err("undeclared-div"))]

use lang::int::{u64, u8};

pub trait Tr { fn f() -> u64; }
pub struct S;
impl Tr for S {
    fn f() -> u64 { 1u64 }
}
pub struct W<T> { pub x: T }
impl<T: Tr> Tr for W<T> {
    fn f() -> u64 {
        let y: u64 = T::f();
        let z: u64 = Self::f();
        z
    }
}

pub fn main() -> u8 {
    let r: u64 = W::<S>::f();
    u8::truncate(r)
}
