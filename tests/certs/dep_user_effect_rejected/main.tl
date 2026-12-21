//! A dependency's method declares its own effect; its caller declares nothing.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::Logger;

pub fn record(l: &Logger) { l.log() }

pub fn main() -> u8 { 0u8 }
