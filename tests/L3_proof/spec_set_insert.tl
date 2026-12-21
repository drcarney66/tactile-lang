//! An element inserted into a set of machine integers must fit the element type.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub open(pub) ghost fn same(a: Set<u8>) -> Prop { a.subset(a) }

pub law bad(s: Set<u8>) ensures same(s.insert((200u8 as Nat) + (100u8 as Nat))) by crush([same]);

pub fn main() -> u8 { 0u8 }
