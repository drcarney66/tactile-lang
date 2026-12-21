//! A trait impl's law is never elaborated, so the unit is refused: `w.val()` is 1.
#![oracle(rejected)]

use lang::int::u8;

pub trait Zeroed {
    fn val(&self) -> u8;
    law is_zero(a: Self) ensures a.val() == 0u8;
}

pub struct W { pub v: u8 }

impl Zeroed for W {
    open fn val(&self) -> u8 { 1u8 }
    law is_zero(a) by simp;
}

pub fn main() -> u8 {
    let w = W { v: 0u8 };
    w.val()
}
