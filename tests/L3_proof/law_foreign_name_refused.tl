//! `std::os::time::Duration` is not this file's `Duration`, so `Duration` has values.
#![oracle(unproved("unsupported path in a specification"))]

use lang::int::{u8, u64};
use lang::ghost_num::{Nat, Prop};
use std::alloc::box::Box;

pub enum Duration { D(u8, Box<std::os::time::Duration>) }

pub law bad(x: Duration) ensures 1 == 2 {
    match x {
        D(n, inner) => {
            bad(inner);
        }
    }
}

pub fn main() -> u8 { 0u8 }
