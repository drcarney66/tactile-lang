//! In a default method of a `?Discard` trait, `Self` may be linear and the body consumes it.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};
use lang::marker::Discard;

pub trait Swallow: ?Discard { fn swallow(self) -> u32 { 0u32 } }

fn main() -> u8 { 0u8 }
