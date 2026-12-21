//! Every result of a fold must fit the type of its accumulator.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::{u64, u8};
use lang::seq::Seq;

pub open(pub) ghost fn t(s: Seq<u64>, z: u8) -> Nat { s.fold(z, |a, b| b) as Nat }

pub law bad() ensures t(Seq::singleton(1000u64), 0u8) == 1000 by crush([t]);

pub fn main() -> u8 { 0u8 }
