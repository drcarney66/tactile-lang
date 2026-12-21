//! A `&mut self` method does not borrow a field matched behind `&mut &`.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64};

pub struct I { pub n: u64 }
impl I {
    fn set(&mut self) { self.n = 5u64; }
}
pub struct S { pub inner: I }

fn f(s: &mut &S) {
    match s {
        S { inner } => inner.set(),
    }
}

pub fn main() -> u8 {
    let x = S { inner: I { n: 0u64 } };
    let mut r = &x;
    f(&mut r);
    if x.inner.n == 5u64 { 0u8 } else { 1u8 }
}
