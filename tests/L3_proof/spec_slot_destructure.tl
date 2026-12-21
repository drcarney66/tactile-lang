//! A destructured tuple element built without a type is checked where it is used.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;
use lang::seq::Seq;

pub open(pub) ghost fn inv(v: Seq<u8>) -> u8 requires v.len() > 0 { !(v.index_at(0)) }

pub law p() ensures { let (a, b) = (Seq::singleton((200u8 as Nat) + 100), 1u8); inv(a) } == 0u8 by crush([inv]);

pub fn main() -> u8 { 0u8 }
