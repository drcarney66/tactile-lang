//! A move made by a match guard was not seen by the arms tried after it.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

fn take(v: Vec<u32>) -> bool { false }

pub fn f(v: Vec<u32>, n: u32) {
    match n {
        _ if take(v) => {}
        _ => {
            let w: Vec<u32> = v;
        }
    }
}

fn main() -> u8 { 0u8 }
