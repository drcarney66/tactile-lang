//! Nothing verifies a local `fn`, so one with an obligation is not a pass.
#![oracle(unproved("is never verified"))]

use lang::int::{u8, u64};

fn f() {
    fn g(x: u64) -> u64 { x + 1u64 }
}
pub fn main() -> u8 { 0u8 }
