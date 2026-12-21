//! Front-end negative oracle: a tuple index past the end is an error, also as a write.
#![oracle(check_err("unknown-name"))]

use lang::int::u32;

pub fn main() -> (r: u32) {
    let mut t = (1u32, 2u32);
    t.3 = 4u32;
    t.0
}
