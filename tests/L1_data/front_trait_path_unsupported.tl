//! Front-end negative oracle: a call through a trait path has no code.
#![oracle(unproved("calls through a trait path are not supported"))]

use lang::int::u32;

pub trait T { fn f(&self) -> u32; }

pub struct S;

impl T for S {
    fn f(&self) -> u32 { 2u32 }
}

pub fn main() -> (r: u32) {
    T::f(&S)
}
