//! `Speak for S` is in a later file of `dep` than the call that needs it, and `S` derives
//! `Clone`: the call still does what that `impl` says.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::m::quiet;

pub fn main_quiet() {
    quiet();
}

fn main() -> u8 {
    main_quiet();
    0u8
}
