//! Every back end dropped a destructuring assignment, so `x` kept its value: it is refused.
#![oracle(check_err("invalid-assign-target"))]

use lang::int::{u8, u64};

pub fn main() -> u8 {
    let mut x = 1u64;
    let mut y = 2u64;
    (x, y) = (y, x);
    assert(x == 1u64);
    0u8
}
