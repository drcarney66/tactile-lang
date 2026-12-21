//! A sequence element of machine type must fit it.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;
use lang::seq::Seq;

pub open(pub) ghost fn one() -> Seq<u8> { Seq::cons((200u8 as Nat) + 100, Seq::empty()) }

pub law seq_holds_300() ensures one().index_at(0) as Nat == 300 by crush([one]);

pub fn main() -> u8 { 0u8 }
