//! `go` and `S::step` recurse into each other through `drive`, and `impl Step for S` is in a later
//! file than the call that instantiates `drive` with `S`.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("trait-bound-unsatisfied"))]

use dep::b::go;

pub fn main_quiet() -> u64 {
    go(1u64)
}

fn main() -> u8 {
    let x = main_quiet();
    0u8
}
