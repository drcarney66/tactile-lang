//! Front-end negative oracle: a trait default method called by path has no code.
#![oracle(unproved("calls to trait default methods are not supported"))]

use lang::int::u32;

pub trait T {
    fn one(&self) -> u32;
    fn two(&self) -> u32 { 2u32 }
}

pub struct S;

impl T for S {
    fn one(&self) -> u32 { 1u32 }
}

pub fn main() -> (r: u32) {
    S::two(&S)
}
