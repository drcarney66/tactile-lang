//! `let _ = t` dropped a `linear` value without consuming it.
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }

pub fn f() {
    let t = mk();
    let _ = t;
}

fn main() -> u8 { 0u8 }
