use lang::int::{i8, u8};

pub trait Sat { fn saturating_mul(self, rhs: i8) -> i8; }
impl Sat for i8 { fn saturating_mul(self, rhs: i8) -> i8 { 0i8 } }

pub fn one() -> u8 { 1u8 }
