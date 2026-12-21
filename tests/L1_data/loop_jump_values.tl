//! `break v`, `break`, `return` and labelled jumps with the types their targets have.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u32, u64};
use lang::bool::bool;

fn pick(n: u8) -> u8 with div {
    let r: u8 = loop {
        if n > 3u8 {
            break n;
        }
        break 7u8;
    };
    r
}

fn second(c: bool) -> u64 with div {
    let x: u64 = loop {
        if c {
            break 1u64;
        }
        break 2u64;
    };
    x
}

fn nested(c: bool) -> u32 with div + trap {
    let mut i = 0u32;
    'outer: loop {
        if i == 10u32 {
            break 'outer i;
        }
        i += 1u32;
        let mut j = 0u32;
        while j < 2u32 {
            j += 1u32;
            if c {
                continue 'outer;
            }
        }
    }
}

fn unit_return(c: bool) {
    if c {
        return;
    }
}

pub fn main() -> u8 with div + trap {
    unit_return(true);
    if pick(5u8) != 5u8 { return 1u8; }
    if pick(1u8) != 7u8 { return 2u8; }
    if second(true) != 1u64 { return 3u8; }
    if nested(false) != 10u32 { return 4u8; }
    if nested(true) != 10u32 { return 5u8; }
    0u8
}
