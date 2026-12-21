//! A map lookup key must fit the key type.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;
use lang::option::Option;

pub open(pub) ghost fn rd(m: Map<u8, u8>) -> Nat {
    match m.get(1000) { Option::Some(x) => x as Nat, Option::None => 0 }
}

pub law bad() ensures rd(|k: u8| Option::Some(k)) == 1000 by crush([rd]);

pub fn main() -> u8 { 0u8 }
