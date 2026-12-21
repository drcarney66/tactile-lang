//! A shorthand binding nothing names still owns its linear field.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

linear struct L { t: Tok }

pub fn f(l: L) -> u32 {
    let L { t } = l;
    0u32
}

fn main() -> u8 { 0u8 }
