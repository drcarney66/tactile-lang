//! A deferred block runs after the value of its block, `break`, `return` or function tail is
//! computed, so that value does not see what the deferred block writes.
#![oracle(faithful)]
#![run(0)]

use lang::copy::Copy;
use lang::int::{u8, u64};

#[derive(Copy)]
struct Pair {
    a: u64,
    b: u64,
}

fn block_tail() -> u64 {
    let mut x = 1u64;
    let y = {
        defer { x = 2u64; }
        x
    };
    y
}

fn early_return() -> u64 {
    let mut x = 1u64;
    defer { x = 2u64; }
    return x;
}

fn function_tail() -> u64 {
    let mut x = 1u64;
    defer { x = 2u64; }
    x
}

fn match_arm(c: bool) -> u64 {
    let mut x = 5u64;
    let y = match c {
        true => {
            defer { x = 6u64; }
            x
        }
        false => 0u64,
    };
    y
}

fn loop_break() -> u64 with div {
    let mut x = 7u64;
    let r: u64 = loop {
        defer { x = 8u64; }
        break x;
    };
    r
}

fn nested_return() -> u64 {
    let mut x = 1u64;
    defer { x = 2u64; }
    {
        defer { x = 3u64; }
        return x;
    }
}

fn aggregate() -> Pair {
    let mut p = Pair { a: 1u64, b: 2u64 };
    let q = {
        defer { p.a = 10u64; }
        p
    };
    q
}

pub fn main() -> u8 with div {
    if block_tail() != 1u64 { return 1u8; }
    if early_return() != 1u64 { return 2u8; }
    if function_tail() != 1u64 { return 3u8; }
    if match_arm(true) != 5u64 { return 4u8; }
    if loop_break() != 7u64 { return 5u8; }
    if nested_return() != 1u64 { return 6u8; }
    let q = aggregate();
    if q.a != 1u64 || q.b != 2u64 { return 7u8; }
    0u8
}
