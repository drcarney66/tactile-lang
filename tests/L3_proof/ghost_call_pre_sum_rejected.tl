//! A bound on one sum does not bound a sum with another summand in it.
#![oracle(unproved("precondition of a specification function call may not hold"))]

use lang::ghost_num::Nat;
use lang::int::u8;

ghost fn g(x: Nat, y: Nat) -> (r: Nat)
    requires x + y <= 100
    ensures r == x
{ x }

ghost fn f(a: Nat, b: Nat, c: Nat) -> (r: Nat)
    requires a + b <= 100 && c <= 100
    ensures r == c
{ g(c, a) }

ghost fn twice(a: Nat, b: Nat) -> (r: Nat)
    requires a + b <= 100
    ensures r == a
{ g(a, a) }

pub fn main() -> u8 { 0u8 }
