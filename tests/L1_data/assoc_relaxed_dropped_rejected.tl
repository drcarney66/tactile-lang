//! A value of an associated type declared `?Discard` may be linear, so generic code consumes it.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};
use lang::marker::Discard;

linear struct Tok { n: u32 }

pub trait Source { type Out: ?Discard; fn make() -> Self::Out; }

pub struct Src {}

impl Source for Src {
    type Out = Tok;
    fn make() -> Tok { Tok { n: 1u32 } }
}

fn run<S: Source>() -> u32 { let o = S::make(); 0u32 }

pub fn f() -> u32 { run::<Src>() }

fn main() -> u8 { 0u8 }
