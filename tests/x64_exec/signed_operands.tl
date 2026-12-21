//! x86_64 execution test: a signed value that reaches an operation straight from a method call,
//! `if` or block, with no `let` between, is read as signed. `main` returns the number of the first
//! failing check, or 0.
//! expect: 0
use lang::int::{u8, u16, i8, i16, i64};

pub struct S { pub v: i8 }
impl S { fn get(&self) -> i8 { self.v.wrapping_sub(1i8) } }

fn sub_narrow(p: i8) -> i64 { i64::narrow(p.wrapping_sub(1i8)) }
fn sub_as(p: i8) -> i64 { p.wrapping_sub(1i8) as i64 }
fn chain(p: i8) -> i64 { i64::narrow(p.wrapping_mul(3i8).wrapping_add(p)) }
fn neg(p: i16) -> i64 { i64::narrow(p.wrapping_neg()) }
fn cast(q: u8) -> i64 { i64::narrow(q.cast_signed()) }
fn shr(p: i8) -> i8 { p.wrapping_sub(1i8) >> 1u32 }
fn wshr(p: i8) -> i64 { i64::narrow(p.wrapping_shr(1u32)) }
fn div(p: i8) -> i8 { p.wrapping_sub(2i8) / 2i8 }
fn rem(p: i8) -> i8 { p.wrapping_sub(2i8) % 5i8 }
fn lt(p: i8) -> bool { p.wrapping_sub(1i8) < 0i8 }
/// An overflowed `wrapping_mul` on the right of a `cast_signed` result: 182 * 182 is -32412.
fn le(x: i16, q: u16) -> bool { q.cast_signed() <= x.wrapping_mul(x) }
fn block(p: i8) -> i64 { i64::narrow({ p.wrapping_sub(1i8) }) }
fn cond(p: i8, c: bool) -> i64 { i64::narrow(if c { p.wrapping_sub(1i8) } else { p }) }
fn minus(p: i8) -> i64 { i64::narrow(-(p.wrapping_sub(1i8))) }
fn sum(p: i8) -> i64 { i64::narrow(p.wrapping_sub(1i8) + p.wrapping_sub(2i8)) }
fn elem(p: i8) -> i64 { let a = [p.wrapping_sub(1i8); 2usize]; i64::narrow(a[1usize]) }
fn tup(p: i8) -> i64 { let t = (p.wrapping_sub(1i8), 0u8); i64::narrow(t.0) }
fn meth(p: i8) -> i64 { let s = S { v: p }; i64::narrow(s.get()) }
fn range(p: i8) -> u8 { match p.wrapping_sub(1i8) { -5i8..=-1i8 => 1u8, _ => 2u8 } }

pub fn main() -> u8 {
    if sub_narrow(0i8) != (-1i64) { return 1u8; }
    if sub_as(0i8) != (-1i64) { return 2u8; }
    if chain(100i8) != (-112i64) { return 3u8; }
    if neg(5i16) != (-5i64) { return 4u8; }
    if cast(255u8) != (-1i64) { return 5u8; }
    if shr(0i8) != (-1i8) { return 6u8; }
    if wshr(-4i8) != (-2i64) { return 7u8; }
    if div(0i8) != (-1i8) { return 8u8; }
    if rem(-5i8) != (-2i8) { return 9u8; }
    if !lt(0i8) { return 10u8; }
    if le(182i16, 0u16) { return 11u8; }
    if block(0i8) != (-1i64) { return 12u8; }
    if cond(0i8, true) != (-1i64) { return 13u8; }
    if minus(0i8) != 1i64 { return 14u8; }
    if sum(0i8) != (-3i64) { return 15u8; }
    if elem(0i8) != (-1i64) { return 16u8; }
    if tup(0i8) != (-1i64) { return 17u8; }
    if meth(0i8) != (-1i64) { return 18u8; }
    if range(0i8) != 1u8 { return 19u8; }
    0u8
}
