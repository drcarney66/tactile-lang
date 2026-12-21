//! The value of `break 'outer v` flowed into the innermost loop's loan variable, so a loan could
//! leave through the outer loop unseen and the borrowed local be written while still borrowed.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u32, u8};

pub fn f() -> u32 with div {
    let mut x: u32 = 0u32;
    let r: &u32 = 'outer: loop {
        loop {
            break 'outer &x;
        }
    };
    x = 7u32;
    *r
}

fn main() -> u8 { 0u8 }
