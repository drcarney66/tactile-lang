//! A `break` cannot leave a closure's body for a loop around it.
#![oracle(check_err("break-outside-loop"))]

use lang::int::u8;

fn f() with div {
    loop {
        let g = || {
            break;
        };
    }
}

pub fn main() -> u8 { 0u8 }
