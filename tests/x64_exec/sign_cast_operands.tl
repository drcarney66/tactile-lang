//! x86_64 execution test: `cast_signed`/`cast_unsigned` only read their receiver, so several
//! operands may name the same local around them. `main` returns the number of the first failing
//! check, or 0.
//! expect: 0
use lang::int::{u8, u32, u64, i64};

fn square(p: u64) -> i64 { p.cast_signed() * p.cast_signed() }
fn sub(a: i64, b: i64) -> i64 { a - b }
fn mixed(p: u64) -> i64 { sub(p.cast_signed(), p.cast_signed() + 1i64) }
fn back(q: i64) -> u64 { q.cast_unsigned() ^ q.cast_unsigned() }
fn both(p: u64) -> u64 { let a = [p, p.cast_signed().cast_unsigned()]; p + a[0usize] + a[1usize] }

pub fn main() -> u8 {
    if square(9u64) != 81i64 { return 1u8; }
    if square(18446744073709551613u64) != 9i64 { return 2u8; }
    if mixed(18446744073709551615u64) != (-1i64) { return 3u8; }
    if back(-5i64) != 0u64 { return 4u8; }
    if both(3u64) != 9u64 { return 5u8; }
    0u8
}
