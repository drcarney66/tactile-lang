//! expect: 0
// Explicit and implicit discriminants that differ keep variants apart.
use lang::int::{u8, u64};

pub const K: u64 = 3u64;
pub enum E { A = K, B = 1 + 1, C = 0, D, F = 7, G }

fn tag(e: E) -> u8 {
    match e { E::A => 1u8, E::B => 2u8, E::C => 3u8, E::D => 4u8, E::F => 5u8, E::G => 6u8 }
}

pub fn main() -> u8 {
    if tag(E::A) != 1u8 || tag(E::B) != 2u8 || tag(E::C) != 3u8 { return 1u8; }
    if tag(E::D) != 4u8 || tag(E::F) != 5u8 || tag(E::G) != 6u8 { return 2u8; }
    if E::A == E::D || E::F == E::C { return 3u8; }
    0u8
}
