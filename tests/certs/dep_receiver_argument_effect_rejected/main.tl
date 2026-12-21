//! A dependency's method does what the receiver's type argument does: `u32`'s `work` declares
//! `Steps`, which `go` leaves out.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::Wrap;
use lang::int::{u8, u32};

pub fn go(w: &Wrap<u32>) { w.run() }

pub fn main() -> u8 { 0u8 }
