//! Folds keep their machine meaning: the accumulator wraps at its own width.
#![oracle(pass)]

use lang::int::{u64, u8};
use lang::seq::Seq;

pub type Small = u8;

pub open(pub) ghost fn wrap_add_u8(a: Small, b: Small) -> Small { a.wrapping_add(b) }

pub open(pub) ghost fn wrap_add_u64(a: u64, b: u64) -> u64 { a.wrapping_add(b) }

pub open(pub) ghost fn sum_named(s: Seq<u8>) -> u8 { s.fold(0u8, wrap_add_u8) }

pub open(pub) ghost fn sum_bare(s: Seq<u8>) -> u8 { s.fold(0u8, |acc, x| acc.wrapping_add(x)) }

pub open(pub) ghost fn sum_typed(s: Seq<u8>) -> u8 { s.fold(0u8, |acc: u8, x: u8| acc.wrapping_add(x)) }

pub open(pub) ghost fn sum_block(s: Seq<u64>) -> u64 {
    s.fold(0u64, |a: u64, b: u64| -> u64 { a.wrapping_add(b) })
}

pub open(pub) ghost fn sum_let(s: Seq<u64>) -> u64 {
    let r: u64 = s.fold(0u64, wrap_add_u64);
    wrap_add_u64(r, s.fold(0u64, wrap_add_u64))
}

pub open(pub) ghost fn largest(s: Seq<u64>) -> u64 { s.fold(0u64, |a, b| a.max(b)) }

pub open(pub) ghost fn from_seed(s: Seq<u8>, z: u8) -> u8 { s.fold(z, |a, b| a.wrapping_add(b)) }

pub law named_wraps() ensures sum_named(Seq::empty().push(200u8).push(100u8)) == 44u8 by crush([sum_named]);

pub law bare_wraps() ensures sum_bare(Seq::empty().push(200u8).push(100u8)) == 44u8 by crush([sum_bare]);

pub law typed_wraps() ensures sum_typed(Seq::empty().push(200u8).push(100u8)) == 44u8 by crush([sum_typed]);

pub law largest_of_two() ensures largest(Seq::singleton(3u64).push(9u64)) == 9u64 by crush([largest]);

pub law seed_wraps() ensures from_seed(Seq::singleton(1u8), 255u8) == 0u8 by crush([from_seed]);

pub law block_and_let_empty() ensures sum_block(Seq::empty()) == sum_let(Seq::empty()) by crush([sum_block, sum_let]);

pub fn main() -> u8 { 0u8 }
