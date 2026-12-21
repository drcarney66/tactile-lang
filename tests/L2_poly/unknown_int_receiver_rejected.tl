//! A method of an integer not yet given a type was not checked: `incr` changed `x` while `r`
//! borrowed it.
#![oracle(check_err("unknown-receiver"))]

use lang::int::{u8, u64};

trait Incr {
    fn incr(&mut self);
}

impl Incr for u64 {
    fn incr(&mut self) { *self = 7u64; }
}

fn f() -> u64 {
    let mut x = 5;
    let r = &x;
    x.incr();
    let v: u64 = *r;
    let y: u64 = x;
    v
}

pub fn main() -> u8 { 0u8 }
