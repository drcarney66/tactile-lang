//! No check covers an effect operation's `requires`, so a call of it is not proven.
#![oracle(unproved("the `requires` of a function outside this unit is not checked: `E::op`"))]

use lang::int::{u8, u64};

pub effect E {
    fn op(x: u64)
        requires x < 10u64;
}
fn f() with E {
    E::op(100u64);
}
pub fn main() -> u8 { 0u8 }
