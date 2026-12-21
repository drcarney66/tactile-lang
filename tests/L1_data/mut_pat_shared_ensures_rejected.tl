//! A field bound behind `&mut &` cannot be given to a `&mut` method.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct I { pub n: u64 }
impl I {
    fn set(&mut self)
        ensures self.n == 5u64
    { self.n = 5u64; }
}
pub struct S { pub i: I }

fn f(s: &mut &S) {
    let S { i } = s;
    I::set(i);
}

pub fn main() -> u8 {
    let x = S { i: I { n: 0u64 } };
    let mut r = &x;
    f(&mut r);
    assert(x.i.n == 0u64);
    if x.i.n == 5u64 { 0u8 } else { 1u8 }
}
