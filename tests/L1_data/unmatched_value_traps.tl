//! A `match` that owes a value and finds no arm traps; it does not go on with an unset value.
//! The prover refuses such a match, and the front end checks coverage for enums only.
#![oracle(refuted("pick.unreachable"))]
#![run(133)]

use lang::int::{u8, u64};

fn pick(x: u64) -> u64 {
    match x {
        0u64 => 7u64,
        1u64 => 8u64,
    }
}

pub fn main() -> u8 {
    if pick(5u64) == 0u64 { return 1u8; }
    2u8
}
