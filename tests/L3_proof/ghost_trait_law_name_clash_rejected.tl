//! A trait law is about the `impl`'s own method, not an inherent one of the same name.
#![oracle(unproved("another method of the type has its name"))]

use lang::bool::bool;
use lang::cmp::Eq;
use lang::int::u8;

pub ghost enum G { A, B }

impl G {
    pub open(pub) ghost fn eq(self, other: G) -> bool {
        match (self, other) { (G::A, G::A) => true, (G::B, G::B) => true, _ => false }
    }
}

impl Eq for G {
    open(pub) fn eq(&self, other: &G) -> bool { true }
    law eq_spec(a, b) {
        match a {
            G::A => match b { G::A => {}, G::B => {} },
            G::B => match b { G::A => {}, G::B => {} },
        }
    }
}

pub fn main() -> u8 { 0u8 }
