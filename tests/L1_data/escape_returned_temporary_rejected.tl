//! An array literal is a temporary of the function's frame: its slice may not be returned.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

fn lit() -> &[u64] { &[11u64, 22u64] }

pub fn main() -> u8 {
    let s = lit();
    u8::truncate(s[0usize] + s[1usize])
}
