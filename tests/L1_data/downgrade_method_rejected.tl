//! A `&` made from a `&mut` is shared: it does not lend itself mutably to a `&mut self` method.
#![oracle(rejected)]

use lang::int::{u8, u64};

pub struct P { pub x: u64 }

impl P {
    fn add(&mut self, v: u64) { self.x = v; }
}

pub fn main() -> u8 {
    let mut p = P { x: 1u64 };
    let s: &P = &mut p;
    s.add(5u64);
    u8::truncate(p.x)
}
