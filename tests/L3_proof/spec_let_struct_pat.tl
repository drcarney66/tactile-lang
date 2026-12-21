//! A struct pattern in a spec `let` is refused: it would bind nothing, and `x` would be the const.
#![oracle(unproved("pattern in a spec `let`"))]

use lang::int::{u64, u8};

pub struct W { pub x: u8 }
pub const x: u64 = 1000;

pub law p(w: W) ensures ({ let W { x } = w; x }) as u8 == 1000u64 by crush([]);

pub fn main() -> u8 { 0u8 }
