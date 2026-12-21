//! Each copy of a `Copy` value is dropped, so a type with a `Drop` cannot be one.
#![oracle(check_err("copy-drop"))]

use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::u8;

pub struct W { pub v: u8 }

impl Copy for W {
    fn copy(&self) -> (r: W)
        ensures r == *self
    {
        *self
    }
}

impl Drop for W {
    fn drop(self) {}
}

pub fn main() -> u8 { 0u8 }
