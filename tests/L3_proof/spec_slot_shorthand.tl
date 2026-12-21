//! A struct shorthand field must fit the field type.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::int::{u64, u8};
use lang::seq::Seq;

pub struct W { pub s: Seq<u8> }
pub open(pub) ghost fn wl(w: W) -> u8 requires w.s.len() > 0 { !(w.s.index_at(0)) }

pub law p() ensures { let s: Seq<u64> = Seq::singleton(1000u64); wl(W { s }) } == 0u8 by crush([wl]);

pub fn main() -> u8 { 0u8 }
