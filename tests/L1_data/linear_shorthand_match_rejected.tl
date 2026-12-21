//! A shorthand binding in a match arm, never read, drops a linear value.
#![oracle(check_err("linear-leak"))]

use lang::int::{u8, u64};

linear struct L { v: u64 }
linear enum P { A { a: L }, B }

fn f(p: P) {
    match p {
        P::A { a } => {}
        P::B => {}
    }
}

pub fn main() -> u8 { 0u8 }
