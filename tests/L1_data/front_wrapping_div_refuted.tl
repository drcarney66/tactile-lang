//! `wrapping_div` still divides: its divisor must be shown nonzero.
#![oracle(refuted("ratio.div0(x / y)"))]

use lang::int::u64;

fn ratio(x: u64, y: u64) -> (r: u64) {
    x.wrapping_div(y)
}

pub fn main() -> (r: u64) {
    ratio(10u64, 2u64)
}
