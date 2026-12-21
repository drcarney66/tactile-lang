//! A trait's `&mut self` method on a parameter of generic type, reached through `&`.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64};

pub trait Bump {
    fn bump(&mut self);
}

pub struct S { pub n: u64 }

impl Bump for S {
    fn bump(&mut self) {
        self.n = 1u64;
    }
}

fn poke<T: Bump>(x: &T) {
    x.bump();
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    poke(&s);
    0u8
}
