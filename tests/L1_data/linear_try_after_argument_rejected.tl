//! A `?` after a `linear` value was already evaluated for the same call left and dropped it.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};
use lang::result::Result;

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
fn two(t: Tok, x: u32) -> u32 { eat(t).wrapping_add(x) }

pub fn f(r: Result<u32, u32>) -> Result<u32, u32> {
    let t = mk();
    let n = two(t, r?);
    Result::Ok(n)
}

fn main() -> u8 { 0u8 }
