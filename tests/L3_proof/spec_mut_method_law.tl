//! A law may not use a function that writes through `&mut`. Its model is a pure function of the
//! values passed, so `c.next() == c.next()` was proven while `main` gets 0 and then 1.
#![oracle(unproved("executable fn not elaborated from Core0: C::next"))]

use lang::int::{u64, u8};

pub struct C { pub n: u64 }
impl C {
    pub open(pub) fn next(&mut self) -> (r: u64) {
        let r = self.n;
        self.n = r.wrapping_add(1u64);
        r
    }
}

pub law same(c: C) ensures c.next() == c.next() by crush([C::next]);

pub fn main() -> u8 {
    let mut c = C { n: 0u64 };
    let a = c.next();
    let b = c.next();
    if a == b { 0u8 } else { 1u8 }
}
