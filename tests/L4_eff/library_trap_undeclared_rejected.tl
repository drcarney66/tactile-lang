//! A std function that traps, called by a function that declares no effects.
#![oracle(check_err("row-outgrows-boundary"))]

use std::os::exit::abort_process;

pub fn f() -> u32 { abort_process() }

fn main() -> u8 { let x = f(); 0u8 }
