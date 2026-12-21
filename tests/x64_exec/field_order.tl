//! x86_64 execution test: record fields are placed by name, not by the order written, in literals
//! and in patterns, for structs and record variants.
//! expect: 0
use lang::int::{u8, u64};
pub struct P { pub x: u64, pub y: u64 }
pub enum E { R { a: u64, b: u64 }, N }
pub enum M { R { a: u8, b: u64 }, N }
fn literal_order() -> u64 { let p = P { y: 1u64, x: 2u64 }; p.x }
fn variant_order_mixed() -> u64 {
    let e = E::R { b: 1u64, a: 2u64 };
    match e { E::R { a, b } => a * 10u64 + b, E::N => 0u64 }
}
fn variant_order_types() -> u8 {
    let e = M::R { b: 300u64, a: 2u8 };
    match e { M::R { b, a } => u8::truncate(b) + a, M::N => 0u8 }
}
fn pattern_skip() -> u64 { let p = P { x: 1u64, y: 2u64 }; let P { y, .. } = p; y }
fn pattern_rename_swap() -> u64 { let p = P { x: 1u64, y: 2u64 }; let P { y: x, x: y } = p; x * 10u64 + y }
fn variant_pattern_order() -> u64 {
    match (E::R { a: 1u64, b: 2u64 }) { E::R { b, a } => a * 10u64 + b, E::N => 0u64 }
}
pub fn main() -> u8 {
    if literal_order() != 2u64 { return 1u8; }
    if variant_order_mixed() != 21u64 { return 2u8; }
    if variant_order_types() != 46u8 { return 3u8; }
    if pattern_skip() != 2u64 { return 4u8; }
    if pattern_rename_swap() != 21u64 { return 5u8; }
    if variant_pattern_order() != 12u64 { return 6u8; }
    0u8
}
