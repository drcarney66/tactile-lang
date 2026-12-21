//! x86_64 execution test: `truncate` of a signed value into a wider type sign-extends, wherever
//! the value comes from. `main` returns the number of the first failing check, or 0.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i16, i32, i64, isize};

const NEG: i8 = -3i8;
const WIDE: i64 = i64::truncate(NEG);
const UWIDE: u32 = u32::truncate(-2i8);

struct S { v: i8, w: i16 }
impl S {
    fn get(&self) -> i8 { self.v.wrapping_sub(1i8) }
    fn wide(&self) -> u64 { u64::truncate(self.w) }
}
enum E { A(i8), B }

fn i16_of(x: i8) -> i16 { i16::truncate(x) }
fn i32_of(x: i8) -> i32 { i32::truncate(x) }
fn i64_of(x: i8) -> i64 { i64::truncate(x) }
fn isize_of(x: i8) -> isize { isize::truncate(x) }
fn u16_of(x: i8) -> u16 { u16::truncate(x) }
fn u32_of(x: i16) -> u32 { u32::truncate(x) }
fn u64_of(x: i32) -> u64 { u64::truncate(x) }
fn usize_of(x: i8) -> usize { usize::truncate(x) }
fn deref(r: &i8) -> i64 { i64::truncate(*r) }
fn pick(x: i8) -> i8 { x }

/// Every `i8` against the value-preserving `narrow`.
fn all_i8() -> bool {
    let mut ok = true;
    let mut n = 0u32;
    for i in 0u16..256u16 {
        let x: i8 = u8::truncate(i).cast_signed();
        let same16: i16 = i16::narrow(x);
        let same32: i32 = i32::narrow(x);
        let same64: i64 = i64::narrow(x);
        if i16::truncate(x) != same16 { ok = false; }
        if i32::truncate(x) != same32 { ok = false; }
        if i64::truncate(x) != same64 { ok = false; }
        if u64::truncate(x) != same64.cast_unsigned() { ok = false; }
        if u32::truncate(x) != same32.cast_unsigned() { ok = false; }
        if u16::truncate(x) != same16.cast_unsigned() { ok = false; }
        n += 1u32;
    }
    ok && n == 256u32
}

pub fn main() -> u8 {
    if !all_i8() { return 1u8; }
    if i16_of(-1i8) != (-1i16) || i32_of(-127i8 - 1i8) != (-128i32) { return 2u8; }
    if i64_of(-5i8) != (-5i64) || isize_of(-6i8) != (-6isize) { return 3u8; }
    if i64_of(127i8) != 127i64 || u16_of(127i8) != 127u16 { return 4u8; }
    if u16_of(-1i8) != 65535u16 || u32_of(-2i16) != 4294967294u32 { return 5u8; }
    if u64_of(-1i32) != 18446744073709551615u64 { return 6u8; }
    if usize_of(-1i8) != 18446744073709551615usize { return 7u8; }
    if WIDE != (-3i64) || UWIDE != 4294967294u32 { return 8u8; }
    if i32::truncate(NEG) != (-3i32) { return 9u8; }
    let s = S { v: -7i8, w: -8i16 };
    if i64::truncate(s.v) != (-7i64) || i32::truncate(s.get()) != (-8i32) { return 10u8; }
    if s.wide() != 18446744073709551608u64 { return 11u8; }
    let arr = [-9i8, 9i8];
    if i64::truncate(arr[0usize]) != (-9i64) { return 12u8; }
    let t = (-10i8, 0u8);
    if i64::truncate(t.0) != (-10i64) { return 13u8; }
    let e = E::A(-11i8);
    let got = match e { E::A(x) => i64::truncate(x), E::B => 0i64 };
    if got != (-11i64) { return 14u8; }
    let k = -12i8;
    if deref(&k) != (-12i64) { return 15u8; }
    let z = 0i8;
    if i64::truncate(z.wrapping_sub(13i8)) != (-13i64) { return 16u8; }
    if i64::truncate(243u8.cast_signed()) != (-13i64) { return 17u8; }
    if i64::truncate(pick(-14i8)) != (-14i64) { return 18u8; }
    let c = k < z;
    if i64::truncate(if c { k } else { z }) != (-12i64) { return 19u8; }
    if i64::truncate({ k - 1i8 }) != (-13i64) { return 20u8; }
    if i64::truncate(k >> 1u32) != (-6i64) || i64::truncate(k / 5i8) != (-2i64) { return 21u8; }
    if i64::truncate(i16::truncate(k)) != (-12i64) { return 22u8; }
    if u64::truncate(k.wrapping_neg()) != 12u64 { return 23u8; }
    if i32::truncate(-k) != 12i32 || i32::truncate(-(z.wrapping_add(5i8))) != (-5i32) { return 24u8; }
    let mut m = 100i8;
    m = m.wrapping_add(100i8);
    if i64::truncate(m) != (-56i64) { return 25u8; }
    if 0i64.wrapping_add(i64::truncate(m)) != (-56i64) { return 26u8; }
    0u8
}
