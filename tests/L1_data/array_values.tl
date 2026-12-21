//! Fixed arrays are values: copies, by-value parameters and returned arrays must not share
//! storage, element updates must cover the whole element, and a value must survive later calls
//! and a long chain of branches. Every check below once failed in the verified back end while
//! the unit reported `verdict=pass`.
#![oracle(pass)]
#![run(0)]

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u64, usize};

#[derive(Copy, Eq)]
pub struct Pair {
    pub x: u64,
    pub y: u64,
}

fn make(x: u64) -> [u64; 4] with trap {
    [x, x + 1u64, x + 2u64, x + 3u64]
}

fn scribble(y: u64) -> u64 with trap {
    let a: [u64; 4] = [y, y, y, y];
    let b: [u64; 4] = [y, y, y, y];
    a[0usize] + b[3usize]
}

pub fn returned(x: u64) -> u64 with trap {
    let a: [u64; 4] = make(x);
    let j = scribble(100u64);
    a[0usize] + a[3usize] + j - 200u64
}

pub fn copied(x: u64) -> u64 with trap {
    let mut a: [u64; 4] = [x, x, x, x];
    let b: [u64; 4] = a;
    a[0usize] = 99u64;
    b[0usize] * 10u64 + a[0usize]
}

fn poke(mut a: [u64; 4]) -> u64 with trap {
    a[0usize] = 50u64;
    a[0usize]
}

pub fn by_value(x: u64) -> u64 with trap {
    let a: [u64; 4] = [x, x, x, x];
    let p = poke(a);
    a[0usize] * 100u64 + p
}

/// The bound of `data[idx[0]]` is proven from `idx`, which the copy `j` must not overwrite.
pub fn index_through_copy() -> u64 {
    let idx: [usize; 2] = [0usize, 0usize];
    let mut j = idx;
    j[0usize] = 100000000usize;
    let mut data: [u64; 4] = [0u64; 4];
    data[idx[0usize]] = 7u64;
    data[0usize]
}

/// The add is proven not to overflow from `a`, which the copy `b` must not overwrite.
pub fn add_after_copy() -> u64 {
    let a: [u64; 2] = [1u64, 1u64];
    let mut b = a;
    b[0usize] = 0xffff_ffff_ffff_ffffu64;
    a[0usize] + 1u64
}

pub fn struct_update(i: usize) -> u64 with trap {
    let mut a: [Pair; 3] =
        [Pair { x: 1u64, y: 2u64 }, Pair { x: 3u64, y: 4u64 }, Pair { x: 5u64, y: 6u64 }];
    a[i] = Pair { x: 7u64, y: 8u64 };
    a[0usize].x + 10u64 * a[0usize].y + 100u64 * (a[1usize].x + a[1usize].y)
        + (a[2usize].x + a[2usize].y)
}

pub fn struct_splat(v: u64) -> u64 with trap {
    let a: [Pair; 3] = [Pair { x: v, y: v + 1u64 }; 3];
    a[0usize].x + a[1usize].y * 10u64 + a[2usize].y * 100u64
}

/// Elements wider than 32 words.
pub fn wide_elements(i: usize, v: u64) -> u64 with trap {
    let mut a: [[u64; 40]; 3] = [[0u64; 40]; 3];
    let mut row: [u64; 40] = [v; 40];
    row[39usize] = v + 1u64;
    a[i] = row;
    row[0usize] = 999u64;
    a[i][0usize] * 10u64 + a[i][39usize] + a[0usize][39usize] + row[0usize]
}

fn same(x: u64) -> u64 {
    x
}

pub fn long_chain(x: u64, c: u64) -> u64 with trap {
    let keep: u64 = same(x) + 7u64;
    let mut s: u64 = 0u64;
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    if c > 0u64 { s = s + 1u64; }
    s + keep
}

pub fn main() -> u8 with trap {
    if returned(10u64) != 23u64 { return 1u8; }
    if copied(1u64) != 109u64 { return 2u8; }
    if by_value(2u64) != 250u64 { return 3u8; }
    if index_through_copy() != 7u64 { return 4u8; }
    if add_after_copy() != 2u64 { return 5u8; }
    if struct_update(2usize) != 736u64 { return 6u8; }
    if struct_splat(1u64) != 221u64 { return 7u8; }
    if wide_elements(2usize, 3u64) != 1033u64 { return 8u8; }
    if long_chain(100u64, 1u64) != 177u64 { return 9u8; }
    0u8
}
