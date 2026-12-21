//! `Shout::eq` for `S` is in a later file of `dep` than `a.eq(&b)`, which the checker takes for the
//! derived `eq` while the back ends call `Shout's` with `World`.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("impl-shadowed"))]

use dep::m::quiet;

pub fn main_quiet() -> bool {
    quiet()
}

fn main() -> u8 {
    let x = main_quiet();
    0u8
}
