//! Generic code may drop a value of an associated type that is not declared `?Discard`, so no
//! linear type is bound to one.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

pub trait Source { type Out; fn pull(self) -> Self::Out; }

pub struct Src {}

impl Source for Src {
    type Out = Tok;
    fn pull(self) -> Tok { let Src {} = self; Tok { n: 1u32 } }
}

fn run<S: Source>(s: S) { let o = s.pull(); }

pub fn f() { run(Src {}); }

fn main() -> u8 { 0u8 }
