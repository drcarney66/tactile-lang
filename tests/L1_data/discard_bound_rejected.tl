//! A generic parameter is `Discard` unless relaxed: a linear value is not passed to one, which
//! may drop it.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }

fn dropit<T>(t: T) {}

pub fn drops() {
    dropit(mk());
}

fn main() -> u8 { 0u8 }
