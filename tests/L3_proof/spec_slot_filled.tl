//! A user function reached through a `Seq::` path does not build a value of the expected type:
//! the path does not name it.
#![oracle(unproved("unresolved path: Seq::filled"))]

use lang::int::{u64, u8};
use lang::seq::Seq;

pub open(pub) ghost fn inv(v: Seq<u8>) -> u8 requires v.len() > 0 { !(v.index_at(0)) }
pub open(pub) ghost fn filled(x: u64, n: u64) -> Seq<u64> { Seq::singleton(x) }

pub law p() ensures inv(Seq::filled(1000u64, 1u64)) == 0u8 by crush([inv]);

pub fn main() -> u8 { 0u8 }
