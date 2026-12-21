//! A generic bound on a parameter fixed only by an associated-type equality went unchecked, so
//! `dup` copied a linear token through `I: Peek<Item = &T>` and consumed both copies.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::copy::Copy;

linear struct Tok { n: u32 }
trait Use: ?Discard { fn use_it(self) -> u32; }
impl Use for Tok { fn use_it(self) -> u32 { let Tok { n } = self; n } }

trait Peek { type Item; fn peek(&self) -> Self::Item from self; }

fn dup<T: Copy + Use, I: Peek<Item = &T> + ?Discard>(i: &I) -> u32 {
    let r = i.peek();
    (*r).use_it()
}

pub fn caller<J: Peek<Item = &Tok> + ?Discard>(j: &J) -> u32 {
    dup(j)
}

fn main() -> u8 { 0u8 }
