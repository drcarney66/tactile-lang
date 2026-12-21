//! Comparisons that one word answers: fieldless enums, single-field structs, and tests against a
//! payload-less variant. A generic function nothing calls needs no code.
#![oracle(pass)]
#![run(0)]

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u64};
use lang::option::Option;

#[derive(Copy, Eq)]
pub enum Colour {
    Red,
    Green,
    Blue,
}

pub struct Metres(pub u64);

pub enum Entry {
    Full(u64),
    Empty,
}

pub fn colour(n: u64) -> Colour {
    if n == 0u64 { Colour::Red } else { if n == 1u64 { Colour::Green } else { Colour::Blue } }
}

pub fn entry(n: u64) -> Entry {
    if n == 0u64 { Entry::Empty } else { Entry::Full(n) }
}

pub fn lookup(n: u64) -> Option<u64> {
    if n == 0u64 { Option::None } else { Option::Some(n) }
}

pub fn keep<T>(x: T) -> T {
    x
}

pub fn main() -> u8 {
    if colour(1u64) != Colour::Green { return 1u8; }
    if colour(1u64) == colour(2u64) { return 2u8; }
    if Metres(2u64) != Metres(2u64) { return 3u8; }
    if Metres(2u64) == Metres(3u64) { return 4u8; }
    if entry(0u64) != Entry::Empty { return 5u8; }
    if entry(3u64) == Entry::Empty { return 6u8; }
    if lookup(0u64) != Option::None { return 7u8; }
    if lookup(4u64) == Option::None { return 8u8; }
    0u8
}
