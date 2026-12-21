//! A dependency's generic function asks for `Eat<Tok>`, which this crate's `impl Eat<u32>` is
//! not.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use dep::m::{Eat, go};

struct Mine;

impl Eat<u32> for Mine {
    fn eat(&self, t: u32) -> u32 { t }
}

pub fn run() -> u32 {
    let m = Mine;
    go(&m)
}

fn main() -> u8 { 0u8 }
