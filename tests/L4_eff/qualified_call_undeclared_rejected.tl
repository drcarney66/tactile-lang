//! `exit` named by its full path, by a function that declares no effects.
#![oracle(check_err("row-outgrows-boundary"))]

pub fn quit() { std::os::exit::exit(3u8) }

fn main() -> u8 { quit(); 0u8 }
