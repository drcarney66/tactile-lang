//! Honest pattern bindings, range domains and preconditions keep their meaning.
#![oracle(pass)]

use lang::ghost_num::{Int, Nat};
use lang::int::{i8, u32, u64, u8, usize};
use lang::option::Option;
use lang::seq::Seq;

pub enum E { A(u8, u64), B { x: u8, y: u64 }, C }
pub enum T { Leaf(u8), Node(u64, u8) }

pub open(pub) ghost fn take(v: u8) -> u8 { v }
pub open(pub) ghost fn mka() -> E { E::A(7u8, 1000u64) }
pub open(pub) ghost fn mkb() -> E { E::B { x: 9u8, y: 1000u64 } }
pub open(pub) ghost fn mkn() -> T { T::Node(1000u64, 3u8) }
pub open(pub) ghost fn first(s: Seq<u8>) -> u8 requires s.len() > 0 { s.index_at(0) }

pub law enum_arm() ensures take(match mka() { E::A(v, w) => v, E::B { x, y } => x, E::C => 1u8 }) == 7u8 by crush([take, mka]);

pub law wild_arm() ensures take(match mkb() { E::B { x, y } => x, _ => 2u8 }) == 9u8 by crush([take, mkb]);

pub law tuple_scrutinee()
    ensures take(match (mka(), mkb()) { (E::A(v, _), E::B { x, .. }) => v, _ => 0u8 }) == 7u8
    by crush([take, mka, mkb]);

pub law let_tuple() ensures take({ let (p, q) = (3u8, 1000u64); p }) == 3u8 by crush([take]);

pub law tuple_field_position()
    ensures first(Seq::singleton(match mkn() { T::Leaf(a) => a, T::Node(_, b) => b })) == 3u8
    by crush([first, mkn]);

pub law signed_domain() ensures forall x in -5..5 { x >= -5 && x < 5 } by crush([]);

pub law inclusive_domain() ensures forall x in 0..=255u8 { x <= 255u8 } by crush([]);

pub law lower_bound_domain(k: u8, n: u8) requires 1u8 <= k ensures forall i in (k - 1u8)..n { i < n } by crush([]);

pub open(pub) ghost fn signed_index(x: i8, s: Seq<u8>) -> u8
    requires x >= 0i8 && x < 2i8 && s.len() == 2 && s.index_at(x) == 7u8
{ s.index_at(x) }

pub law signed_index_holds() ensures signed_index(1i8, Seq::empty().push(0u8).push(7u8)) == 7u8 by crush([signed_index]);

pub open(pub) ghost fn small(x: i8) -> u8 requires x >= 0i8 requires x as Nat < 10 { 0u8 }
pub open(pub) ghost fn outer(y: i8) -> u8 requires y >= 0i8 && y as Nat < 10 { small(y) }

pub law two_clauses() ensures outer(3i8) == 0u8 by crush([small, outer]);

pub open(pub) ghost fn div(a: u32, d: u32) -> u32 requires d != 0u32 requires a / d == 1u32 { a / d }

pub law divisor_nonzero() ensures div(3u32, 2u32) == 1u32 by crush([div]);

pub open(pub) ghost fn prev(xs: Seq<u8>, i: usize) -> u8
    requires i > 0usize
    requires i < xs.len()
    requires xs.index_at(i - 1) <= 255u8
{ xs.index_at(i - 1) }

pub law index_below() ensures prev(Seq::empty().push(3u8).push(4u8), 1usize) == 3u8 by crush([prev]);

pub fn main() -> u8 { 0u8 }
