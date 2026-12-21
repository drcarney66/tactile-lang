//! A `?` that leaves the function while a `linear` value is live was accepted.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};
use lang::result::Result;

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub fn f(r: Result<u32, u32>) -> Result<u32, u32> {
    let t = mk();
    let x = r?;
    let n = eat(t);
    Result::Ok(x.wrapping_add(n))
}

fn main() -> u8 { 0u8 }
