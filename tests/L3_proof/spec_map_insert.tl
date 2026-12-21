//! A value inserted into a map of machine integers must fit the value type.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;
use lang::option::Option;

pub open(pub) ghost fn rd(m: Map<u8, u8>) -> Nat {
    match m.get(0u8) { Option::Some(x) => x as Nat, Option::None => 0 }
}

pub law bad(m: Map<u8, u8>)
    ensures rd(m.insert(0u8, (200u8 as Nat) + (100u8 as Nat))) == 300
    by crush([rd]);

pub fn main() -> u8 { 0u8 }
