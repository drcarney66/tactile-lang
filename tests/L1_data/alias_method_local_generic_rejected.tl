//! A method whose result is a type parameter may still return a reference: `T` is `&C` here, and
//! the body borrows its local. Members were not checked for this, so it verified with a dangling
//! reference.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct Id { pub z: u64 }
pub struct W { pub k: u64 }

pub trait Conv<T> {
    fn conv(&self, c: &C) -> T from c;
}

impl Conv<&C> for Id {
    fn conv(&self, c: &C) -> &C from c {
        c
    }
}

impl W {
    pub fn escape<T, K: Conv<T>>(&self, k: &K) -> T {
        let local = C { n: self.k };
        k.conv(&local)
    }
}

fn view(c: &C) -> (n: u64)
    ensures n == c.n
{
    c.n
}

fn run() -> u64 {
    let w = W { k: 5u64 };
    let id = Id { z: 0u64 };
    let r: &C = w.escape::<&C, Id>(&id);
    view(r)
}

pub fn main() -> u8 {
    u8::truncate(run())
}
