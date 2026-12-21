//! The dependency's type is not `Copy`, whatever its doc comment mentions. A single file read the
//! comment as `derive(Copy)` and passed.
#![oracle(check_err("use-after-move"))]

use dep::m::Once;

fn take(t: Once) {}

pub fn f(t: Once) { take(t); take(t); }

fn main() -> u8 { 0u8 }
