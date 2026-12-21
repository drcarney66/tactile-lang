//! A type parameter not relaxed with `?Discard` may be dropped, so it cannot be a linear type.
//! The bound was not enforced: `sink(h)` discarded a linear value.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u8, u64};

linear struct H { fd: u64 }

fn sink<T>(x: T) {}

fn f(h: H) { sink(h); }

pub fn main() -> u8 { 0u8 }
