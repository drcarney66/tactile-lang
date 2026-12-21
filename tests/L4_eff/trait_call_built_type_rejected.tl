//! The cycle built `W<W<T>>` from its own parameter and passed it on, so `T` never got
//! smaller: it passed without `div` and never returned.
#![oracle(check_err("undeclared-div"))]

use lang::int::{u8, u64};
pub struct S;
pub struct W<T> { pub x: T }
pub trait Tr { fn f(x: Self) -> u64; }
impl Tr for S { fn f(x: S) -> u64 { 1u64 } }
impl<T: Tr> Tr for W<T> {
    fn f(x: W<T>) -> u64 { let w: W<W<T>> = W { x: x }; h(w) }
}
pub fn h<U: Tr>(p: W<U>) -> u64 { U::f(p.x) }
pub fn main() -> u8 {
    let r: u64 = h(W { x: W { x: S } });
    u8::truncate(r)
}
