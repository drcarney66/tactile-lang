//! A generic cycle through a trait call passed `&W<W<S>>` on every round: `h(&w)` calls
//! `W<S>::f`, which builds `w` again. It passed without `div` and overflowed the stack.
#![oracle(check_err("undeclared-div"))]

use lang::int::{u8, u64};
pub trait Tr { fn f() -> u64; }
pub struct S;
impl Tr for S { fn f() -> u64 { 1u64 } }
pub struct W<T> { pub x: T }
impl<T: Tr> Tr for W<T> {
    fn f() -> u64 {
        let w: W<W<S>> = W { x: W { x: S } };
        h(&w)
    }
}
pub fn h<U: Tr>(p: &W<U>) -> u64 { U::f() }
pub fn main() -> u8 {
    let w: W<W<S>> = W { x: W { x: S } };
    let r: u64 = h(&w);
    u8::truncate(r)
}
