//! Front-end negative oracle: `todo()` requires `false`; a unit that calls it is not proved.
#![oracle(unproved("`todo()` is open proof debt"))]

use lang::int::u64;

pub fn later() -> u64 with trap {
    todo()
}

pub fn main() -> (r: u64) {
    7u64
}
