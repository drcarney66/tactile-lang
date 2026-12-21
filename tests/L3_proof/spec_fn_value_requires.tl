//! A function mapped over a sequence cannot drop its preconditions.
#![oracle(unproved("a function with preconditions may not be used as a value"))]

use lang::int::u64;
use lang::seq::Seq;

pub open(pub) ghost fn add_small(a: u64) -> u64
    requires a < 10u64
{ a + 1u64 }

pub open(pub) ghost fn bumped(s: Seq<u64>) -> Seq<u64> { s.map(add_small) }
pub open(pub) ghost fn first_of(s: Seq<u64>) -> u64 { bumped(s).index_at(0) }

pub law u64_above_max()
    ensures first_of(Seq::singleton(18446744073709551615u64)) > 18446744073709551615u64
    by eval([first_of, bumped, add_small]);

pub fn main() -> u8 { 0u8 }
