//! `Display::fmt(x, f)` writes through `f`: into a `String` that needs `Alloc`.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::result::Result;
use std::alloc::string::String;
use std::fmt::{Display, FmtError};

pub fn h(x: u32) -> Result<(), FmtError> {
    let mut s = String::new();
    Display::fmt(&x, &mut s)
}

fn main() -> u8 { 0u8 }
