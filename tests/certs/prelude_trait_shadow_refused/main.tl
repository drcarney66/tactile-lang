//! `Eq` here is `lang`'s, from the prelude, whose law is false of this `eq`; `t::Eq` is not in scope,
//! and proving its law says nothing of the trait implemented.
#![oracle(unproved("cannot tell which trait `Eq` is implemented"))]

use lang::int::{u8, u64};
mod t;

pub struct S { pub tag: u64 }

impl Eq for S {
    open fn eq(&self, other: &S) -> bool { true }
    law eq_spec(a, b) by simp;
}

pub fn main() -> u8 { 0u8 }
