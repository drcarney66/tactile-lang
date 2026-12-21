//! Honest map and set programs keep their meaning: values that fit are stored and read back.
#![oracle(pass)]

use lang::ghost_num::Nat;
use lang::int::{u64, u8};
use lang::option::Option;

pub ghost struct S { pub m: Map<u8, u8> }

pub open(pub) ghost fn rd(m: Map<u8, u8>) -> Nat {
    match m.get(0u8) { Option::Some(x) => x as Nat, Option::None => 0 }
}

pub law insert_in_range(m: Map<u8, u8>) ensures rd(m.insert(0u8, 100u8 + 100u8)) == 200 by crush([rd]);

pub open(pub) ghost fn bump(m: Map<u8, u8>) -> u8 {
    match m.get(0u8) { Option::Some(x) => x.wrapping_add(200u8), Option::None => 1u8 }
}

pub law read_value_wraps(m: Map<u8, u8>) ensures bump(m.insert(0u8, 100u8)) == 44u8 by crush([bump]);

pub open(pub) ghost fn largest(m: Map<u8, u64>) -> u64 {
    match m.get(0u8) { Option::Some(x) => x.max(5u64), Option::None => 5u64 }
}

pub law read_value_max(m: Map<u8, u64>) ensures largest(m.insert(0u8, 9u64)) == 9u64 by crush([largest]);

pub law let_bound_map(m: Map<u8, u8>)
    ensures { let m2: Map<u8, u8> = m.insert(1u8, 2u8); m2.get(1u8) == Option::Some(2u8) }
    by crush([]);

pub open(pub) ghost fn mk(m: Map<u8, u8>) -> S { S { m: m.insert(1u8, 7u8) } }

pub law map_field(m: Map<u8, u8>) ensures mk(m).m.get(1u8) == Option::Some(7u8) by crush([mk]);

pub law closure_map()
    ensures { let f: Map<u8, u8> = |k: u8| Option::Some(k); f.get(3u8) == Option::Some(3u8) }
    by crush([]);

pub law set_subset_refl(a: Set<u8>) ensures a.subset(a) by crush([]);

pub law set_subset_elim(a: Set<u8>, b: Set<u8>, x: u8)
    requires a.subset(b) && a.contains(x)
    ensures b.contains(x)
    by crush([]);

pub fn main() -> u8 { 0u8 }
