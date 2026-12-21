//! A dependency's `Feeds<T>: Eat<T>` asks an `impl Feeds<Tok>` for `Eat<Tok>`, not the `Eat<u32>`
//! the type has.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("supertrait-unsatisfied"))]

use lang::int::{u32, u8};
use dep::m::{Eat, Feeds, Tok, one};

struct Mine;

impl Eat<u32> for Mine {
    fn eat(&self, t: u32) -> u32 { t }
}

impl Feeds<Tok> for Mine {}

pub fn run() -> u32 {
    one()
}

fn main() -> u8 { 0u8 }
