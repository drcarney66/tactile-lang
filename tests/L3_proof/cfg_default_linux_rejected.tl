//! The default `cfg` is x86_64-linux, the only build: there `f` returns 2 and `g` is wrong.
#![oracle(rejected)]

use lang::int::{u64, u8};

#[cfg(target_os = "macos")]
fn f() -> (r: u64) ensures r == 1u64 { 1u64 }

#[cfg(target_os = "linux")]
fn f() -> (r: u64) ensures r == 2u64 { 2u64 }

fn g() -> (r: u64) ensures r == 1u64 { f() }

pub fn main() -> u8 {
    if g() == 1u64 { 0u8 } else { 7u8 }
}
