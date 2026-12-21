//! `Drop for G` is in a later file of `dep` than the function that drops a `G`, so that drop
//! would be checked as doing nothing.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("drop-away-from-type"))]

use dep::a::drop_it;

fn quiet() {
    drop_it();
}

fn main() -> u8 {
    quiet();
    0u8
}
