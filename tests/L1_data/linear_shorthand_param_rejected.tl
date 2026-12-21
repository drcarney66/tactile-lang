//! A shorthand binding in a parameter pattern, never read, drops a linear value.
#![oracle(check_err("linear-leak"))]

use lang::int::{u8, u64};

linear struct L { v: u64 }
linear struct P { a: L }

fn f(P { a }: P) {}

pub fn main() -> u8 { 0u8 }
