//! An unknown attribute is refused: `#[ensure(..)]`, a typo for the clause, would drop the claim
//! and `one` would be accepted returning 2.
#![oracle(check_err("unknown-attribute"))]

use lang::int::{u64, u8};

#[ensure(r == 1u64)]
fn one() -> (r: u64) {
    2u64
}

pub fn main() -> u8 {
    if one() == 1u64 { 0u8 } else { 1u8 }
}
