//! A closure returning a captured value is checked where it is applied.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::{u64, u8};
use lang::seq::Seq;

pub open(pub) ghost fn m(xs: Seq<u8>, ys: Seq<u64>) -> Seq<u8> { xs.map({ let g = |z| z; |x| g(ys.index_at(0)) }) }

pub law p() ensures m(Seq::empty().push(1u8), Seq::empty().push(1000u64)).index_at(0) == 1000u64 by crush([m]);

pub fn main() -> u8 { 0u8 }
