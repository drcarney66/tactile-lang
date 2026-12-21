//! A generic writer's `W::E` is `Alloc` where `W` is `String`; the caller declares nothing.
#![oracle(check_err("row-outgrows-boundary"))]

use std::alloc::string::String;
use std::fmt::Write;

fn put<W: Write>(w: &mut W) with W::E { let _ = w.write_str("x"); }

pub fn make() -> usize {
    let mut s = String::new();
    put(&mut s);
    s.len()
}

fn main() -> u8 { let n = make(); 0u8 }
