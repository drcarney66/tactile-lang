//! A law of another crate's trait is proved for each impl or the unit is refused: this `eq`
//! says `S { tag: 1 }` equals `S { tag: 2 }`.
#![oracle(rejected)]

use lang::cmp::Eq;
use lang::int::{u64, u8};

pub struct S { pub tag: u64 }

impl Eq for S {
    open fn eq(&self, other: &S) -> bool { true }
    law eq_spec(a, b) by simp;
}

pub fn main() -> u8 {
    let a = S { tag: 1u64 };
    let b = S { tag: 2u64 };
    if a.eq(&b) { 1u8 } else { 0u8 }
}
