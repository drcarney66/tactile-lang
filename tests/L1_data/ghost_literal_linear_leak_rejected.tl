//! A literal in executable code moved a linear value into a `ghost` field of a type parameter,
//! and the value was not then seen to be linear.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
struct H<T: ?Discard> { ghost t: T }
pub fn drops() { let h = H { ghost t: mk() }; }

fn main() -> u8 { 0u8 }
