//! A constant's name in a pattern matches that value alone, wherever it is nested; it is not a
//! binding. The back end may refuse a unit, but what it emits must run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};
use lang::option::Option;

const LIMIT: u64 = 10u64;
const OTHER: u64 = 12u64;
const SMALL: u8 = 3u8;
const LETTER: char = 'q';
const NAME: &str = "tl";

fn classify(x: u64) -> u64 {
    match x {
        LIMIT => 1u64,
        OTHER => 2u64,
        _ => 3u64,
    }
}

fn either(x: u64) -> u64 {
    match x {
        LIMIT | OTHER => 1u64,
        _ => 2u64,
    }
}

fn in_option(x: Option<u64>) -> u64 {
    match x {
        Option::Some(LIMIT) => 1u64,
        Option::Some(_) => 2u64,
        Option::None => 3u64,
    }
}

fn in_tuple(a: u8, c: char) -> u64 {
    match (a, c) {
        (SMALL, LETTER) => 1u64,
        (SMALL, _) => 2u64,
        _ => 3u64,
    }
}

fn by_name(s: &str) -> u64 {
    match s {
        NAME => 1u64,
        _ => 2u64,
    }
}

pub fn main() -> u8 {
    if classify(10u64) != 1u64 { return 1u8; }
    if classify(11u64) != 3u64 { return 2u8; }
    if classify(12u64) != 2u64 { return 3u8; }
    if either(12u64) != 1u64 { return 4u8; }
    if either(11u64) != 2u64 { return 5u8; }
    if in_option(Option::Some(10u64)) != 1u64 { return 6u8; }
    if in_option(Option::Some(11u64)) != 2u64 { return 7u8; }
    if in_option(Option::None) != 3u64 { return 8u8; }
    if in_tuple(3u8, 'q') != 1u64 { return 9u8; }
    if in_tuple(3u8, 'r') != 2u64 { return 10u8; }
    if in_tuple(4u8, 'q') != 3u64 { return 11u8; }
    if by_name("tl") != 1u64 { return 12u8; }
    if by_name("tlc") != 2u64 { return 13u8; }
    if by_name("tk") != 2u64 { return 14u8; }
    0u8
}
