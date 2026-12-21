//! Linear values go where `Discard` is relaxed: a `?Discard` parameter, associated type and trait,
//! each consumed by the generic code that holds them.
#![oracle(faithful)]

use lang::int::{u32, u8};
use lang::marker::Discard;

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

fn pass<T: ?Discard>(t: T) -> T { t }

pub trait Source: ?Discard {
    type Out: ?Discard;
    fn pull(self) -> Self::Out;
    fn again(self) -> Self::Out { self.pull() }
}

pub linear struct Src { t: Tok }

impl Source for Src {
    type Out = Tok;
    fn pull(self) -> Tok { let Src { t } = self; t }
}

fn run<S: Source + ?Discard>(s: S) -> S::Out { pass(s.pull()) }

pub fn main() -> (r: u8)
{
    let s = Src { t: Tok { n: 1u32 } };
    if eat(run(s)) == 1u32 { 0u8 } else { 1u8 }
}
