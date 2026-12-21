//! x86_64 execution test: an `if`, block or wide shift as an argument of a call or of a
//! `wrapping_*` method. `main` returns the number of the first failing check, or 0.
//! expect: 0
use lang::int::{u8, u32, u64, i64};

fn if_arg(a: u32, c: bool) -> u32 { a.wrapping_add((if c { 1u32 } else { 0u32 })) }
fn block_arg(a: u32) -> u32 { a.wrapping_mul({ let k = a.wrapping_add(1u32); k }) }
fn and_arg(a: u32, c: bool) -> u32 {
    a.wrapping_add(if c && (a > 1u32 || a == 0u32) { 10u32 } else { 20u32 })
}
fn shr_arg(a: u64) -> u64 { a.wrapping_add((a.wrapping_add(a) >> 32u32)) }
fn shl_arg(a: u64) -> u64 { a.wrapping_add((a.wrapping_add(a) << 40u32)) }
fn id(a: u64) -> u64 { a }
fn call_arg(a: u64) -> u64 { id((a.wrapping_add(a) >> 32u32)) }
fn signed_shr_arg(a: i64) -> i64 { a.wrapping_add((a.wrapping_add(a) >> 40u32)) }

pub fn main() -> u8 {
    if if_arg(5u32, true) != 6u32 { return 1u8; }
    if if_arg(5u32, false) != 5u32 { return 2u8; }
    if block_arg(5u32) != 30u32 { return 3u8; }
    if and_arg(5u32, true) != 15u32 { return 4u8; }
    if shr_arg(5u64) != 5u64 { return 5u8; }
    if shl_arg(1u64) != 2199023255553u64 { return 6u8; }
    if call_arg(2147483648u64) != 1u64 { return 7u8; }
    if signed_shr_arg(-1i64) != (-2i64) { return 8u8; }
    0u8
}
