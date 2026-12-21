//! `dep2` implements `base`'s trait for `dep`'s struct.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("orphan-impl"))]

use dep::m::quiet;

pub fn main_quiet() {
    quiet();
}

fn main() -> u8 {
    main_quiet();
    0u8
}
