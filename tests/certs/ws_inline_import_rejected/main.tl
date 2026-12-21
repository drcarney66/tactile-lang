//! Imports inside an inline module were never checked in a workspace.
//! alone: check_err unknown-name
#![oracle(check_err("use-unresolved"))]

use lang::int::u8;

mod m {
    use crate::Missing;
}

pub fn main() -> u8 { 0u8 }
