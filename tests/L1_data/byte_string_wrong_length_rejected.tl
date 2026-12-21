//! A byte string literal is as long as its bytes: `b"abc"` is no `&[u8; 5]`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, usize};

pub fn longer() -> u8 {
    let x: &[u8; 5] = b"abc";
    x[4usize]
}
