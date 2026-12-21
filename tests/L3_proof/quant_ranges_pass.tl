//! Quantified variables of module, alias, generic-struct and forward-declared types keep their ranges.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u16, u64};

pub struct T { pub v: u8 }

pub mod a {
    use lang::int::u16;
    pub struct T { pub v: u16 }
}

pub type Byte = u8;

pub struct Pair<X, Y> { pub x: X, pub y: Y }
pub struct Outer<A> { pub p: Pair<A, u8> }

pub struct First { pub b: Second }
pub struct Second { pub v: u8 }

pub fn module_type() -> (r: u8)
    ensures forall x: a::T { x.v <= 65535u16 }
{
    0u8
}

pub fn alias_type() -> (r: u8)
    ensures forall x: Byte { x as u64 <= 255u64 }
{
    0u8
}

pub fn generic_fields() -> (r: u8)
    ensures forall o: Outer<u16> { o.p.x <= 65535u16 }
    ensures forall o: Outer<u16> { o.p.y <= 255u8 }
{
    0u8
}

pub fn forward_field() -> (r: u8)
    ensures forall f: First { f.b.v <= 255u8 }
{
    0u8
}

pub fn main() -> u8 {
    0u8
}
