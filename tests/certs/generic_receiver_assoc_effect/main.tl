//! `put` does its receiver's `E`; at a `String` that is the `Alloc` its callers declare.

use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::fmt::Write;

fn put<W: Write>(w: &mut W) with W::E { let _ = w.write_str("x"); }

pub fn make() -> usize with Alloc {
    let mut s = String::new();
    put(&mut s);
    s.len()
}

pub fn main() -> u8 with Alloc { let n = make(); 0u8 }
