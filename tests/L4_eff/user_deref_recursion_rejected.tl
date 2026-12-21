//! `*x` on a type with a hand-written `Deref` calls its `deref`, but verification read
//! `*x` as `x`: the recursion `S::deref` -> `boom` -> `**s` was never seen, so a program
//! that declares no `div` passed and never returned.
#![oracle(unproved("`*` on a value that is not a reference"))]

use lang::deref::Deref;
use lang::int::{u8, u64};

pub struct S { pub v: u64 }

impl Deref for S {
    type Target = u64;
    fn deref(&self) -> &u64 {
        let _ = boom(self);
        &self.v
    }
}

pub fn boom(s: &S) -> u64 { **s }

pub fn main() -> u8 {
    let s = S { v: 1u64 };
    let _ = boom(&s);
    0u8
}
