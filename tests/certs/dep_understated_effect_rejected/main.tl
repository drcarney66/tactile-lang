//! A dependency exits through `std` but declares no effects, so its row understates it.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::Door;

pub fn leave(d: &Door) { d.quit() }

pub fn main() -> u8 { 0u8 }
