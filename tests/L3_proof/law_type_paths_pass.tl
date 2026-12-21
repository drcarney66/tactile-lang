//! Laws over raw pointers, aliases and external paths to built-in types.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u16};
use lang::option::Option;
use std::alloc::box::Box;

pub type Word = u16;

pub struct W { pub p: *const u8, pub n: u8 }

pub enum L { Nil, Cons(u8, Box<L>) }

/// A pointer field leaves the other fields their ranges.
pub law struct_range(w: W)
    ensures w.n < 256
{
}

pub law ptr_sym(p: *const u8, q: *const u8)
    requires p == q
    ensures q == p
{
}

pub law ptr_refl(a: (*const u8, u8))
    ensures a.0 == a.0 && a.1 < 256
{
}

pub law maxes()
    ensures u8::MAX == 255u8 && u16::MAX == 65535u16
{
}

pub law alias_cast(x: u8)
    ensures (x as Word) == x as u16
{
}

pub law external_builtin(x: std::option::Option<u8>)
    ensures x == x
{
}

pub fn main() -> u8 {
    0u8
}
