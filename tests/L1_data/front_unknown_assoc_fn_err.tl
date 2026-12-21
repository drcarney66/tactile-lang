//! Front-end negative oracle: a path into a type, trait or module of the unit must name one of
//! its items.
#![oracle(check_err("unknown-name"))]

use lang::int::u32;

pub struct S { pub v: u32 }

impl S {
    pub fn get(&self) -> u32 { self.v }
}

pub fn main() -> (r: u32) {
    let s = S { v: 3u32 };
    S::got(&s)
}
