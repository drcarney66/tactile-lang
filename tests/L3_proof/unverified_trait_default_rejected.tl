//! Nothing verifies a trait default's body, so one with an obligation is not a pass.
#![oracle(unproved("is never verified"))]

use lang::int::{u8, u64};

trait T {
    fn d(&self) { assert(false); }
}
pub fn main() -> u8 { 0u8 }
