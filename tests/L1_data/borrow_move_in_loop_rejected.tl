//! A loop body was checked once, from the state at entry, so a move in it was never seen to be made
//! again by the next turn, here reached by `continue`. Two owners could then free one buffer.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

fn take(v: Vec<u32>) {}

pub fn f(v: Vec<u32>, n: u32) with div {
    let mut i: u32 = 0u32;
    'outer: while i < n {
        i = i + 1u32;
        loop {
            if i < n {
                take(v);
                continue 'outer;
            }
            break;
        }
    }
}

fn main() -> u8 { 0u8 }
