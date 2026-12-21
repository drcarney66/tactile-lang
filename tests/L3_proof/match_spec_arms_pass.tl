//! Spec `match`es, with catch-all and conjoined arms, are read as they are written.
#![oracle(pass)]
#![run(0)]

use lang::int::u8;
use lang::option::Option;

pub enum E { A, B(u8), C(u8, u8) }

pub fn f(x: Option<u8>) -> (r: u8)
    ensures match x { Option::Some(v) => r == v, Option::None => r == 0u8 }
{
    match x { Option::Some(v) => v, Option::None => 0u8 }
}

pub fn g(e: E) -> (r: u8)
    ensures match e { E::A => r == 0u8, E::B(n) => r == n, E::C(a, b) => r == a }
{
    match e { E::A => 0u8, E::B(n) => n, E::C(a, b) => a }
}

pub fn h(e: E) -> (r: u8)
    ensures (match e { E::A => r == 0u8, _ => r == 1u8 }) && (match e { E::B(n) => r == 1u8, _ => true })
{
    match e { E::A => 0u8, _ => 1u8 }
}

pub fn main() -> u8 {
    let _ = f(Option::Some(0u8));
    let _ = g(E::A);
    let _ = h(E::A);
    0u8
}
