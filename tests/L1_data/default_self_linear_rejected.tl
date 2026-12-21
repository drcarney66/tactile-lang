//! A default method body may drop `Self`, so a linear type does not implement a trait that has
//! one and does not relax `Discard`.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::marker::Sized;

linear struct Tok { n: u32 }

pub trait Swallow: Sized { fn swallow(self) -> u32 { 0u32 } }

impl Swallow for Tok {}

pub fn f() -> u32 { let t = Tok { n: 1u32 }; t.swallow() }

fn main() -> u8 { 0u8 }
