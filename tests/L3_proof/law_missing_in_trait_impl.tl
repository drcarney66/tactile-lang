//! Nothing proves a trait's law for an impl that leaves it out.
#![oracle(rejected)]

use lang::int::u8;

pub trait Zeroed {
    fn val(&self) -> u8;
    law is_zero(a: Self) ensures a.val() == 0u8;
}

pub struct W { pub v: u8 }

impl Zeroed for W {
    open fn val(&self) -> u8 { 1u8 }
}

pub fn main() -> u8 {
    let w = W { v: 0u8 };
    w.val()
}
