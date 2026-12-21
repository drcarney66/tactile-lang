//! x86_64 execution test: checked, wrapping, shift, bit, compare and cast operations at all
//! widths. `main` returns the number of the first failing check, or 0.
//! expect: 0
use lang::int::{u8, u16, u32, u64, usize, i8, i16, i32, i64};

fn add8(a: u8, b: u8) -> u8 { a + b }
fn sub8(a: u8, b: u8) -> u8 { a - b }
fn mul8(a: u8, b: u8) -> u8 { a * b }
fn div8(a: u8, b: u8) -> u8 { a / b }
fn rem8(a: u8, b: u8) -> u8 { a % b }
fn addi8(a: i8, b: i8) -> i8 { a + b }
fn subi8(a: i8, b: i8) -> i8 { a - b }
fn muli8(a: i8, b: i8) -> i8 { a * b }
fn divi8(a: i8, b: i8) -> i8 { a / b }
fn remi8(a: i8, b: i8) -> i8 { a % b }
fn add16(a: u16, b: u16) -> u16 { a + b }
fn mul16(a: u16, b: u16) -> u16 { a * b }
fn muli16(a: i16, b: i16) -> i16 { a * b }
fn divi16(a: i16, b: i16) -> i16 { a / b }
fn mul32(a: u32, b: u32) -> u32 { a * b }
fn muli32(a: i32, b: i32) -> i32 { a * b }
fn divi32(a: i32, b: i32) -> i32 { a / b }
fn mul64(a: u64, b: u64) -> u64 { a * b }
fn muli64(a: i64, b: i64) -> i64 { a * b }
fn divi64(a: i64, b: i64) -> i64 { a / b }
fn remi64(a: i64, b: i64) -> i64 { a % b }
fn shl32(a: u32, b: u32) -> u32 { a << b }
fn shr32(a: u32, b: u32) -> u32 { a >> b }
fn shri32(a: i32, b: u32) -> i32 { a >> b }
fn shl8(a: u8, b: u32) -> u8 { a << b }
fn shri8(a: i8, b: u32) -> i8 { a >> b }
fn lt_u(a: u64, b: u64) -> bool { a < b }
fn lt_s(a: i64, b: i64) -> bool { a < b }
fn ge_i8(a: i8, b: i8) -> bool { a >= b }
fn le_u16(a: u16, b: u16) -> bool { a <= b }
fn gt_i32(a: i32, b: i32) -> bool { a > b }
fn band(a: u64, b: u64) -> u64 { a & b }
fn bor(a: u64, b: u64) -> u64 { a | b }
fn bxor(a: u64, b: u64) -> u64 { a ^ b }
fn bnot8(a: u8) -> u8 { !a }
fn not_b(a: bool) -> bool { !a }
fn wadd32(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
fn wsub8(a: u8, b: u8) -> u8 { a.wrapping_sub(b) }
fn wmul16(a: u16, b: u16) -> u16 { a.wrapping_mul(b) }
fn wmul64(a: u64, b: u64) -> u64 { a.wrapping_mul(b) }

pub fn main() -> u8 {
    if add8(200u8, 55u8) != 255u8 { return 1u8; }
    if sub8(7u8, 7u8) != 0u8 { return 2u8; }
    if mul8(15u8, 17u8) != 255u8 { return 3u8; }
    if div8(250u8, 7u8) != 35u8 { return 4u8; }
    if rem8(250u8, 7u8) != 5u8 { return 5u8; }
    if addi8(-100i8, -28i8) != -127i8 - 1i8 { return 6u8; }
    if subi8(-1i8, 127i8) != -127i8 - 1i8 { return 7u8; }
    if muli8(-16i8, 8i8) != -127i8 - 1i8 { return 8u8; }
    if divi8(-100i8, 7i8) != -14i8 { return 9u8; }
    if remi8(-100i8, 7i8) != -2i8 { return 10u8; }
    if add16(65000u16, 535u16) != 65535u16 { return 11u8; }
    if mul16(255u16, 257u16) != 65535u16 { return 12u8; }
    if muli16(-181i16, 181i16) != -32761i16 { return 13u8; }
    if divi16(-32767i16 - 1i16, 3i16) != -10922i16 { return 14u8; }
    if mul32(65535u32, 65537u32) != 4294967295u32 { return 15u8; }
    if muli32(-46340i32, 46340i32) != -2147395600i32 { return 16u8; }
    if divi32(-7i32, 2i32) != -3i32 { return 17u8; }
    if mul64(4294967295u64, 4294967297u64) != 18446744073709551615u64 { return 18u8; }
    if muli64(-3037000499i64, 3037000499i64) != -9223372030926249001i64 { return 19u8; }
    if divi64(-9223372036854775807i64, -1i64) != 9223372036854775807i64 { return 20u8; }
    if remi64(-17i64, 5i64) != -2i64 { return 21u8; }
    if shl32(1u32, 31u32) != 2147483648u32 { return 22u8; }
    if shr32(2147483648u32, 31u32) != 1u32 { return 23u8; }
    if shri32(-64i32, 4u32) != -4i32 { return 24u8; }
    if shl8(3u8, 7u32) != 128u8 { return 25u8; }
    if shri8(-127i8 - 1i8, 7u32) != -1i8 { return 26u8; }
    if lt_u(18446744073709551615u64, 1u64) { return 27u8; }
    if !lt_s(-1i64, 1i64) { return 28u8; }
    if ge_i8(-127i8 - 1i8, 127i8) { return 29u8; }
    if !le_u16(0u16, 65535u16) { return 30u8; }
    if !gt_i32(0i32, -2147483647i32) { return 31u8; }
    if band(0xf0f0u64, 0xff00u64) != 0xf000u64 { return 32u8; }
    if bor(0xf0f0u64, 0x0f00u64) != 0xfff0u64 { return 33u8; }
    if bxor(0xffffu64, 0x0ff0u64) != 0xf00fu64 { return 34u8; }
    if bnot8(0x0fu8) != 0xf0u8 { return 35u8; }
    if not_b(true) { return 36u8; }
    if wadd32(4294967295u32, 3u32) != 2u32 { return 37u8; }
    if wsub8(0u8, 1u8) != 255u8 { return 38u8; }
    if wmul16(65535u16, 65535u16) != 1u16 { return 39u8; }
    if wmul64(18446744073709551615u64, 18446744073709551615u64) != 1u64 { return 40u8; }
    if u8::truncate(0x1234u64) != 0x34u8 { return 41u8; }
    if u16::truncate(0x12345678u32) != 0x5678u16 { return 42u8; }
    if (200u8 as u64) != 200u64 { return 43u8; }
    if (65535u16 as u32) != 65535u32 { return 44u8; }
    if addi8(-5i8, 0i8).cast_unsigned() != 251u8 { return 45u8; }
    if (4294967295u32).cast_signed() != -1i32 { return 46u8; }
    0u8
}
