//! A `std` function that may loop forever, called by a function that declares only `Alloc`.
#![oracle(check_err("undeclared-div"))]

use std::tools::json::parse_str;

pub fn read() with Alloc { let r = parse_str("1"); }

fn main() -> u8 { 0u8 }
