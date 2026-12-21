//! A map of wider values cannot fill a map slot of narrower ones.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::int::{u64, u8};

pub ghost struct S { pub m: Map<u8, u8> }
pub open(pub) ghost fn mk(m: Map<u8, u64>) -> S { S { m: m } }

pub law bad(m: Map<u8, u64>) ensures mk(m).m == mk(m).m by crush([mk]);

pub fn main() -> u8 { 0u8 }
