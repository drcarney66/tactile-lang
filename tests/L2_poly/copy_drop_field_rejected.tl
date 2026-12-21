//! `G` has a `Drop`, so it is not `Copy`, and a `Copy` type holding it would drop it twice.
#![oracle(check_err("copy-field"))]

use derive::copy::derive;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::u8;

pub struct G { pub v: u8 }

impl Drop for G {
    fn drop(self) {}
}

#[derive(Copy)]
pub enum E { None, Some(G) }

pub fn main() -> u8 { 0u8 }
