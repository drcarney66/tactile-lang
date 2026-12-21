//! Patterns and literals mean what the machine does: literals test their value, and fields are
//! matched by name whatever order they are written in.
#![oracle(pass)]

pub struct S { pub a: u64, pub b: u64 }
pub enum E { A, B { a: u64, b: u64 } }
pub enum C { R, G, B }

pub fn literal_by_name(x: u64) -> (r: u64)
    ensures r == x
{
    let s = S { b: 7u64, a: x };
    s.a
}

pub fn variant_by_name(x: u64, y: u64) -> (r: u64)
    ensures r == y
{
    let e = E::B { a: x, b: y };
    match e {
        E::A => y,
        E::B { b, a } => b,
    }
}

pub fn struct_by_name(x: u64, y: u64) -> (r: u64)
    ensures r == y
{
    let s = S { a: x, b: y };
    let S { b, a } = s;
    b
}

pub fn literal_arm(x: u64) -> (r: u64)
    ensures x != 0u64 || r == 7u64
    ensures x == 0u64 || r == 8u64
{
    match x {
        0u64 => 7u64,
        _ => 8u64,
    }
}

pub fn or_arm(c: C) -> (r: u64)
    ensures r == 1u64 || r == 2u64
{
    match c {
        C::R | C::G => 1u64,
        C::B => 2u64,
    }
}

pub fn main() -> u8 { 0u8 }
