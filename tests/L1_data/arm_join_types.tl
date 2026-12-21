//! The value of an `if` or `match` is typed by all of its arms: a later arm can hold data that a
//! first `None` or unit-like variant says nothing about.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};
use lang::option::Option;
use lang::result::Result;

enum Slot<K, V> {
    Empty,
    Gone,
    Full(K, V),
}

enum Ex {
    Block(u64),
    Other,
}

fn pick(bx: Option<u64>, e: Ex) -> Option<u64> {
    let candidate = match bx {
        Option::Some(_) => Option::None,
        Option::None => {
            match e {
                Ex::Block(blk) => Option::Some(blk),
                _ => Option::None,
            }
        }
    };
    match candidate {
        Option::Some(b) => Option::Some(b),
        Option::None => Option::None,
    }
}

fn copied(s: &Slot<u64, u64>) -> u64 {
    let c = match s {
        Slot::Empty => Slot::Empty,
        Slot::Gone => Slot::Gone,
        Slot::Full(k, v) => Slot::Full(*k, *v),
    };
    match c {
        Slot::Full(k, v) => k.wrapping_mul(1000u64).wrapping_add(v),
        Slot::Empty => 1u64,
        Slot::Gone => 2u64,
    }
}

fn by_if(c: bool, e: Ex) -> u64 {
    let r = if c {
        Option::None
    } else {
        match e {
            Ex::Block(n) => Option::Some((n, n.wrapping_add(1u64))),
            Ex::Other => Option::None,
        }
    };
    match r {
        Option::Some((a, b)) => a.wrapping_mul(100u64).wrapping_add(b),
        Option::None => 9u64,
    }
}

fn either(x: u64) -> u64 {
    let r = match x {
        0u64 => Result::Ok(7u64),
        _ => Result::Err((x, x)),
    };
    match r {
        Result::Ok(v) => v,
        Result::Err((a, b)) => a.wrapping_add(b),
    }
}

pub fn main() -> u8 {
    match pick(Option::None, Ex::Block(7u64)) {
        Option::Some(v) => if v != 7u64 { return 1u8; },
        Option::None => return 2u8,
    }
    match pick(Option::Some(1u64), Ex::Block(7u64)) {
        Option::Some(_) => return 3u8,
        Option::None => {}
    }
    if copied(&Slot::Full(5u64, 6u64)) != 5006u64 { return 4u8; }
    if copied(&Slot::Empty) != 1u64 { return 5u8; }
    if copied(&Slot::Gone) != 2u64 { return 6u8; }
    if by_if(false, Ex::Block(3u64)) != 304u64 { return 7u8; }
    if by_if(true, Ex::Block(3u64)) != 9u64 { return 8u8; }
    if either(0u64) != 7u64 { return 9u8; }
    if either(4u64) != 8u64 { return 10u8; }
    0u8
}
