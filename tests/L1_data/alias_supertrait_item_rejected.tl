//! `Self::Item` of a supertrait in a trait's signature may hold a reference: its result carries what
//! the receiver does. It carried nothing, and a reference to a local escaped.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }

pub trait Src {
    type Item;
}

pub trait Take: Src {
    fn take_one(&mut self) -> Self::Item;
}

pub trait Make {
    fn make(&self, c: &C) -> Self from c;
}

fn run<T: Take + Make>(seed: &T) -> T::Item {
    let mut x = C { n: 5u64 };
    let q = {
        let mut t = seed.make(&x);
        t.take_one()
    };
    x.n = 7u64;
    q
}

pub fn main() -> u8 {
    0u8
}
