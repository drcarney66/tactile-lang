//! x86_64 execution test: a `bool` cast to an integer is 1 or 0 at the target width. `main` returns
//! the number of the first failing check, or 0.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i16, i32, i64, isize};

struct S { on: bool }

fn u8_of(b: bool) -> u8 { b as u8 }
fn u16_of(b: bool) -> u16 { b as u16 }
fn u32_of(b: bool) -> u32 { b as u32 }
fn u64_of(b: bool) -> u64 { b as u64 }
fn usize_of(b: bool) -> usize { b as usize }
fn i8_of(b: bool) -> i8 { b as i8 }
fn i16_of(b: bool) -> i16 { b as i16 }
fn i32_of(b: bool) -> i32 { b as i32 }
fn i64_of(b: bool) -> i64 { b as i64 }
fn isize_of(b: bool) -> isize { b as isize }
fn trunc(b: bool) -> u32 { u32::truncate(b) }

pub fn main() -> u8 {
    if u8_of(true) != 1u8 || u16_of(true) != 1u16 || u32_of(true) != 1u32 { return 1u8; }
    if u64_of(true) != 1u64 || usize_of(true) != 1usize || i8_of(true) != 1i8 { return 2u8; }
    if i16_of(true) != 1i16 || i32_of(true) != 1i32 || i64_of(true) != 1i64 { return 3u8; }
    if isize_of(true) != 1isize || trunc(true) != 1u32 { return 4u8; }
    if u8_of(false) != 0u8 || u64_of(false) != 0u64 || i16_of(false) != 0i16 || trunc(false) != 0u32 { return 5u8; }
    let x = 7u8;
    let s = S { on: x > 3u8 };
    let a = [x == 7u8, x < 2u8];
    if (s.on as u64) + (a[0usize] as u64) + (a[1usize] as u64) != 2u64 { return 6u8; }
    if ((!s.on) as u8) != 0u8 || (true as u16) != 1u16 { return 7u8; }
    let v = [10u8, 20u8];
    if v[(x > 1u8) as usize] != 20u8 { return 8u8; }
    let mut n = 0u32;
    for i in 0u32..10u32 { n += (i > 3u32) as u32; }
    if n != 6u32 { return 9u8; }
    0u8
}
