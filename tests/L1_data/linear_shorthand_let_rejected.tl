//! A shorthand field binding that is never read still holds the value: dropping it was missed,
//! because the binding got a type only where it was used.
#![oracle(check_err("linear-leak"))]

use lang::int::{u8, u64};

linear struct L { v: u64 }
linear struct P { a: L }

fn f(p: P) { let P { a } = p; }

pub fn main() -> u8 { 0u8 }
