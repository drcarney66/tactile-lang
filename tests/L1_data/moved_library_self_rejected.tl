//! A std `String` used after `into_bytes` consumed it, in a single file. The file alone does not say
//! that `into_bytes` takes `self`, and this proved `pass`.
#![oracle(check_err("use-after-move"))]

use lang::int::{u8, usize};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;

fn main() -> u8 with Alloc {
    let s: String = String::from_str("ab");
    let b: Vec<u8> = s.into_bytes();
    let n = s.len();
    0u8
}
