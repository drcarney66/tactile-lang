//! A named lifetime is a borrow like any other: a struct holding one keeps its source borrowed.
#![oracle(check_err("borrow-conflict"))]

use lang::int::u8;

pub struct W<'a> {
    pub r: &'a u8,
}

fn main() -> u8 {
    let mut x = 1u8;
    let w = W { r: &x };
    x = 5u8;
    let v = *w.r;
    assert v == 1u8;
    v
}
