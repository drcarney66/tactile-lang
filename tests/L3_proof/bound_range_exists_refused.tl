//! No sequence of `u8` holds 301: a bound sequence's elements are in range.
#![oracle(unproved("law `exists_high`"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;
use lang::seq::Seq;

pub law ex_from(q: Seq<u8>)
    requires q.len() == 1
    requires q[0] == 301
    ensures exists s: Seq<u8> { s.len() == 1 && s[0] > 300 }
{
}

pub law exists_high()
    ensures exists s: Seq<u8> { s.len() == 1 && s[0] > 300 }
{
    ex_from(Seq::empty().push(301));
}

pub fn main() -> u8 {
    0u8
}
