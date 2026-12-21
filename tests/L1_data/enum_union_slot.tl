//! Enum payload slots shared by variants of different types: each arm proves from its own type.
#![oracle(pass)]
use lang::int::{u8, u32, u64, usize};

pub struct Small { pub a: u8, pub b: u64, pub c: u64 }
pub struct Wide { pub x: u64 }
pub enum E { A(u8), B(u64) }
pub enum S { A(Small), B(Wide) }
pub enum V { A([u8; 4]), B(u64) }

pub fn narrow(e: E) -> u64 {
    match e {
        E::A(a) => {
            let w = a as u64;
            assert(w <= 255u64);
            w + 1u64
        }
        E::B(v) => v,
    }
}

pub fn fields(s: S) -> u64
    requires match s { S::A(m) => m.a != 0u8, S::B(w) => w.x < 100u64 }
{
    match s {
        S::A(m) => (m.a as u64) + 1u64,
        S::B(w) => w.x + 1u64,
    }
}

pub fn elems(v: V) -> u32
    requires match v { V::A(a) => a[0] < 10u8, V::B(n) => n < 5u64 }
{
    match v {
        V::A(a) => {
            let i = 3usize;
            (a[i] as u32) + (a[0] as u32)
        }
        V::B(n) => u32::truncate(n),
    }
}

pub fn main() -> u8 {
    if narrow(E::A(7u8)) != 8u64 { return 1u8; }
    if narrow(E::B(1000u64)) != 1000u64 { return 2u8; }
    0u8
}
