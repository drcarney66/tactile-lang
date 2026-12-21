//! A signed widening once left the sign bits set above the destination width. The leaf back
//! end's 64-bit compare and a one-word struct's equality then read them, so `u32` values
//! compared wrongly under `verdict=pass`.
#![oracle(pass)]
#![run(0)]

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{i8, i16, i32, u32, u64};

#[derive(Copy, Eq)]
pub struct Word32 {
    pub x: u32,
}

pub fn below(a: u32, b: u32) -> u64 {
    let mut r: u64 = 0u64;
    if a < b { r = 1u64; }
    r
}

pub fn same(a: Word32, b: Word32) -> bool {
    a == b
}

pub fn main() -> u8 {
    let x: i16 = 0i16.wrapping_sub(32767i16);
    let y: i32 = x as i32;
    let a = u32::truncate(y);
    if below(a, 4294967295u32) != 1u64 { return 1u8; }
    if below(4294967295u32, a) != 0u64 { return 2u8; }
    let z: i8 = 0i8.wrapping_sub(127i8);
    let w: i32 = z as i32;
    let c = u32::truncate(w);
    if below(c, 4294967295u32) != 1u64 { return 3u8; }
    if !same(Word32 { x: a }, Word32 { x: 4294934529u32 }) { return 4u8; }
    0u8
}
