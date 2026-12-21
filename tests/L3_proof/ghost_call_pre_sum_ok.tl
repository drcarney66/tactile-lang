//! A `requires` over a sum follows from a bound on a larger sum, in any order of the summands.
#![oracle(pass)]

use lang::ghost_num::Nat;
use lang::int::u8;

ghost fn g(x: Nat, y: Nat) -> (r: Nat)
    requires x + y <= 100
    ensures r == x
{ x }

ghost fn three(a: Nat, b: Nat, c: Nat) -> (r: Nat)
    requires a + b + c <= 100
    ensures r == a
{ g(a, c) }

ghost fn four(a: Nat, b: Nat, c: Nat, d: Nat) -> (r: Nat)
    requires a + b + c + d <= 100
    ensures r == c
{ g(c, a) }

pub fn main() -> u8 { 0u8 }
