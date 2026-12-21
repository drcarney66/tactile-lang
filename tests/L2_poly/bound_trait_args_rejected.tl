//! A method reached through `T: Get<u8>` gave any type, not `u8`.
#![oracle(check_err("type-mismatch"))]

use lang::int::u8;
use lang::bool::bool;

pub trait Get<A> {
    fn get(&self) -> A;
}

pub struct S {}

impl Get<u8> for S {
    fn get(&self) -> u8 { 3u8 }
}

fn g<T: Get<u8>>(t: &T) -> u8 {
    let b: bool = t.get();
    match b {
        true => 1u8,
        false => 0u8,
    }
}

pub fn main() -> u8 {
    let s: S = S {};
    g(&s)
}
