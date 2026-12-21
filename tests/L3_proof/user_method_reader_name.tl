//! A `&mut self` method named like a reader writes its receiver: after `o.get()`, `o` is
//! `Some(5)`, so the payload is not 1.
#![oracle(rejected)]

use lang::int::u8;
use lang::option::Option;

pub trait Bump { fn get(&mut self); }

impl Bump for Option<u8> {
    fn get(&mut self) { *self = Option::Some(5u8); }
}

pub fn main() -> u8 {
    let mut o = Option::Some(1u8);
    o.get();
    let r = match o { Option::Some(v) => v, Option::None => 0u8 };
    assert r == 1u8;
    r
}
