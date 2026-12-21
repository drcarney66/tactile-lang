//! A dependency's trait named `Sized` is not the marker: `run` and `dep::go` call each other, so
//! both may diverge, which neither declares.
//! alone: check_err unknown-name
#![oracle(check_err("undeclared-div"))]

use dep::Sized;

pub struct W;

impl Sized for W {
    fn run(&self) {
        dep::go(self)
    }
}

pub fn main() -> u8 {
    let w: W = W;
    w.run();
    0u8
}
