//! A struct that is not `linear` holds a linear value in a `ghost` field only with a `Drop` that
//! consumes it: without one it was dropped unconsumed.
#![oracle(check_err("linear-field"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

struct H { ghost t: Tok }

pub fn f() { let h = H { ghost t: Tok { n: 1u32 } }; }

fn main() -> u8 { 0u8 }
