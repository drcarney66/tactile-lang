//! `#[r#cfg(test)]` is `#[cfg(test)]`: it removes the item, so calling it is refused.
#![oracle(check_err("unknown-name"))]

use lang::int::{u64, u8};

#[r#cfg(test)]
fn other() -> (r: u64)
    ensures r == 1000u64
{
    1000u64
}

pub fn main() -> (code: u8)
    ensures code == 232u8
{
    let r = other();
    u8::truncate(r)
}
