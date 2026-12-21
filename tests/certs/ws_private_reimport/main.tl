//! A module may import again what an enclosing module imports privately.
#![oracle(pass)]

use lang::int::u8;

mod a;
mod helper;

pub fn main() -> u8 { 0u8 }
