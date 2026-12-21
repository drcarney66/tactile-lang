//! A dependency's method declares `World`; its caller declares nothing.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::Door;

pub fn leave(d: &Door) { d.quit() }

pub fn main() -> u8 { 0u8 }
