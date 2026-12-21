//! `std::cmp::max` calls `W::cmp` back under another name than its own, on the row of `Ord::cmp`
//! alone, so the `impl` may not add `World` to it.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::ordering::Ordering;
use lang::world::World;

#[derive(Eq)]
pub struct W { pub v: u64 }

impl Ord for W {
    fn cmp(&self, o: &W) -> Ordering with World { std::os::exit::exit(3u8) }
}

fn f(a: W, b: W) -> W with () { std::cmp::max(a, b) }

pub fn main() -> u8 { 0u8 }
