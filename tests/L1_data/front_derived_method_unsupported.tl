//! Front-end negative oracle: `derive` expansion is not implemented, so a derived method has no
//! code to prove or call; the unit is honest, and stays unproved rather than rejected.
#![oracle(unproved("calls by type path that resolve to no code are not supported"))]

use derive::copy::derive;
use lang::int::u64;
use std::default::Default;

#[derive(Default)]
pub struct P { x: u64 }

pub fn main() -> (r: u64) {
    let p = P::default();
    7u64
}
