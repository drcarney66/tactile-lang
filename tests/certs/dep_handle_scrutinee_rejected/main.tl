//! A dependency's `handle` hides what its scrutinee does.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::quiet;

pub fn main() -> u8 {
    quiet();
    0u8
}
