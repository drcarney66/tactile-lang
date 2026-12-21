//! Verification and the C build both take the x86_64-linux item.
#![oracle(pass)]
#![run(2)]

use lang::int::u8;

#[cfg(target_os = "macos")]
fn f() -> (r: u8) ensures r == 1u8 { 1u8 }

#[cfg(target_os = "linux")]
fn f() -> (r: u8) ensures r == 2u8 { 2u8 }

pub fn main() -> u8 {
    f()
}
