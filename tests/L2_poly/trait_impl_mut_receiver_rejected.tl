//! A generic caller reads only the trait, which takes `&self`; an `impl` taking `&mut self`
//! would write through the caller's shared reference.
#![oracle(check_err("trait-signature"))]

use lang::int::u8;

pub struct W { pub v: u8 }
pub trait Get { fn get(&self) -> u8; }

impl Get for W {
    fn get(&mut self) -> u8 {
        self.v = 7u8;
        1u8
    }
}

pub fn peek<T: Get>(x: &T) -> u8 { x.get() }

pub fn main() -> u8 {
    let w = W { v: 0u8 };
    let _a = peek(&w);
    assert w.v == 0u8;
    w.v
}
