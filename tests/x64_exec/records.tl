//! x86_64 execution test: the record forms the x86_64 pre-check accepts. Fields are filled and
//! bound by position, so literals are in declaration order and patterns take a leading run of it.
//! expect: 0
use lang::int::{u8, u32, u64};
pub struct P { pub x: u64, pub y: u32, pub z: u8 }
impl P {
    fn mk(x: u64) -> P { Self { x, y: 2u32, z: 3u8 } }
}
pub enum E { R { a: u64, b: u32 }, T(u64, u64, u64), N }
/// Every use of `S` lists `hi` before `lo`, against the declaration: they agree, so it is right.
pub enum F { S { lo: u64, hi: u64 }, Z }
fn swapped(f: F) -> u64 { match f { F::S { hi, lo } => hi * 10u64 + lo, F::Z => 0u64 } }
fn lead(p: P) -> u64 { let P { x, y, .. } = p; x * 100u64 + y as u64 }
fn val(e: E) -> u64 {
    match e {
        E::R { a, b } => a * 1000u64 + b as u64,
        E::T(first, ..) => first,
        E::N => 9u64,
    }
}
fn head(e: E) -> u64 { match e { E::R { a, .. } => a, E::T(_, second, _) => second, E::N => 0u64 } }
pub fn main() -> u8 {
    if lead(P::mk(4u64)) != 402u64 { return 1u8; }
    let p = P::mk(7u64);
    let q = P { y: 5u32, ..p };
    if q.x != 7u64 || q.y != 5u32 || q.z != 3u8 { return 2u8; }
    let r = P { x: 8u64, z: 6u8, ..q };
    if r.x != 8u64 || r.y != 5u32 || r.z != 6u8 { return 3u8; }
    if val(E::R { a: 3u64, b: 4u32 }) != 3004u64 { return 4u8; }
    if val(E::T(11u64, 12u64, 13u64)) != 11u64 { return 5u8; }
    if val(E::N) != 9u64 { return 6u8; }
    if head(E::R { a: 3u64, b: 4u32 }) != 3u64 { return 7u8; }
    if head(E::T(11u64, 12u64, 13u64)) != 12u64 { return 8u8; }
    let (m, ..) = (21u64, 22u64);
    if m != 21u64 { return 9u8; }
    if swapped(F::S { hi: 4u64, lo: 2u64 }) != 42u64 { return 10u8; }
    if swapped(F::Z) != 0u64 { return 11u8; }
    0u8
}
