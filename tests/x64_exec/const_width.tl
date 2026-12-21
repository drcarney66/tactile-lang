//! expect: 0
// Each constant equals the value the machine computes from the same operation on parameters.
// The saturating constants are compared with literals only.
use lang::int::{u8, u16, u32, u64, usize, i8, i16, i32, i64};

const NOT_U8: u8 = !0u8;
const NOT_I8: i8 = !0i8;
const NOT_U64: u64 = !0u64;
const SHL_SHR: u8 = (128u8 << 1u32) >> 1u32;
const SHL_U8: u8 = 0xF0u8 << 4u32;
const SHL_I16: i16 = -1i16 << 15u32;
const SHR_I8: i8 = -128i8 >> 3u32;
const SHR_NOT: u32 = !0u32 >> 4u32;
const NOT_SHR: u8 = !(!0u8 >> 4u32);
const TRUNC_U16: u16 = u16::truncate(0x12345u32);
const TRUNC_U8: u8 = u8::truncate(-1i32);
const TRUNC_I8: i8 = i8::truncate(200u32);
const SIGNED: i8 = 200u8.cast_signed();
const UNSIGNED: u8 = (-1i8).cast_unsigned();
const WIDENED: u16 = (!0u8) as u16;
const SEXT: i32 = 200u8.cast_signed() as i32;
const WADD_U8: u8 = 200u8.wrapping_add(100u8);
const WADD_I8: i8 = 127i8.wrapping_add(1i8);
const WSUB_I64: i64 = i64::MIN.wrapping_sub(1i64);
const WMUL_I32: i32 = 100000i32.wrapping_mul(100000i32);
const WNEG_I8: i8 = i8::MIN.wrapping_neg();
const WSHL_I8: i8 = 1i8.wrapping_shl(15u32);
const WSHR_I8: i8 = i8::MIN.wrapping_shr(9u32);
const DIV_I16: i16 = -7i16 / 2i16;
const REM_I16: i16 = -7i16 % 2i16;
const XOR_I8: i8 = -5i8 ^ 3i8;
const SADD_I8: i8 = 100i8.saturating_add(100i8);
const SADD_I8_LOW: i8 = (-100i8).saturating_add(-100i8);
const SSUB_I16: i16 = i16::MIN.saturating_sub(1i16);
const SSUB_U8: u8 = 3u8.saturating_sub(5u8);
const SADD_U16: u16 = 65000u16.saturating_add(1000u16);

struct Bits {}
impl Bits {
    const NOT: u8 = !0u8 >> 1u32;
    const LOW: i8 = (-100i8).saturating_add(-100i8);
}

fn not_u8(x: u8) -> u8 { !x }
fn not_i8(x: i8) -> i8 { !x }
fn not_u64(x: u64) -> u64 { !x }
fn not_u32(x: u32) -> u32 { !x }
fn shl_u8(x: u8, k: u32) -> u8 { x << k }
fn shr_u8(x: u8, k: u32) -> u8 { x >> k }
fn shr_u32(x: u32, k: u32) -> u32 { x >> k }
fn shl_i16(x: i16, k: u32) -> i16 { x << k }
fn shr_i8(x: i8, k: u32) -> i8 { x >> k }
fn trunc_u16(x: u32) -> u16 { u16::truncate(x) }
fn trunc_u8(x: i32) -> u8 { u8::truncate(x) }
fn trunc_i8(x: u32) -> i8 { i8::truncate(x) }
fn signed(x: u8) -> i8 { x.cast_signed() }
fn unsigned(x: i8) -> u8 { x.cast_unsigned() }
fn widen(x: u8) -> u16 { x as u16 }
fn sext(x: i8) -> i32 { x as i32 }
fn wadd_u8(x: u8, y: u8) -> u8 { x.wrapping_add(y) }
fn wadd_i8(x: i8, y: i8) -> i8 { x.wrapping_add(y) }
fn wsub_i64(x: i64, y: i64) -> i64 { x.wrapping_sub(y) }
fn wmul_i32(x: i32, y: i32) -> i32 { x.wrapping_mul(y) }
fn wneg_i8(x: i8) -> i8 { x.wrapping_neg() }
fn wshl_i8(x: i8, k: u32) -> i8 { x.wrapping_shl(k) }
fn wshr_i8(x: i8, k: u32) -> i8 { x.wrapping_shr(k) }
fn div_i16(x: i16, y: i16) -> i16 { x / y }
fn rem_i16(x: i16, y: i16) -> i16 { x % y }
fn xor_i8(x: i8, y: i8) -> i8 { x ^ y }

pub fn main() -> u8 {
    if NOT_U8 != 255u8 || not_u8(0u8) != NOT_U8 { return 1u8; }
    if NOT_I8 != -1i8 || not_i8(0i8) != NOT_I8 { return 2u8; }
    if NOT_U64 != u64::MAX || not_u64(0u64) != NOT_U64 { return 3u8; }
    if SHL_SHR != 0u8 || shr_u8(shl_u8(128u8, 1u32), 1u32) != SHL_SHR { return 4u8; }
    if SHL_U8 != 0u8 || shl_u8(0xF0u8, 4u32) != SHL_U8 { return 5u8; }
    if SHL_I16 != i16::MIN || shl_i16(-1i16, 15u32) != SHL_I16 { return 6u8; }
    if SHR_I8 != -16i8 || shr_i8(-128i8, 3u32) != SHR_I8 { return 7u8; }
    if SHR_NOT != 0x0FFFFFFFu32 || shr_u32(not_u32(0u32), 4u32) != SHR_NOT { return 8u8; }
    if NOT_SHR != 0xF0u8 || not_u8(shr_u8(not_u8(0u8), 4u32)) != NOT_SHR { return 9u8; }
    if TRUNC_U16 != 0x2345u16 || trunc_u16(0x12345u32) != TRUNC_U16 { return 10u8; }
    if TRUNC_U8 != 255u8 || trunc_u8(-1i32) != TRUNC_U8 { return 11u8; }
    if TRUNC_I8 != -56i8 || trunc_i8(200u32) != TRUNC_I8 { return 12u8; }
    if SIGNED != -56i8 || signed(200u8) != SIGNED { return 13u8; }
    if UNSIGNED != 255u8 || unsigned(-1i8) != UNSIGNED { return 14u8; }
    if WIDENED != 255u16 || widen(not_u8(0u8)) != WIDENED { return 15u8; }
    if SEXT != -56i32 || sext(signed(200u8)) != SEXT { return 16u8; }
    if WADD_U8 != 44u8 || wadd_u8(200u8, 100u8) != WADD_U8 { return 17u8; }
    if WADD_I8 != i8::MIN || wadd_i8(127i8, 1i8) != WADD_I8 { return 18u8; }
    if WSUB_I64 != i64::MAX || wsub_i64(i64::MIN, 1i64) != WSUB_I64 { return 19u8; }
    if WMUL_I32 != 1410065408i32 || wmul_i32(100000i32, 100000i32) != WMUL_I32 { return 20u8; }
    if WNEG_I8 != i8::MIN || wneg_i8(i8::MIN) != WNEG_I8 { return 21u8; }
    if WSHL_I8 != i8::MIN || wshl_i8(1i8, 15u32) != WSHL_I8 { return 22u8; }
    if WSHR_I8 != -64i8 || wshr_i8(i8::MIN, 9u32) != WSHR_I8 { return 23u8; }
    if DIV_I16 != -3i16 || div_i16(-7i16, 2i16) != DIV_I16 { return 24u8; }
    if REM_I16 != -1i16 || rem_i16(-7i16, 2i16) != REM_I16 { return 25u8; }
    if XOR_I8 != -8i8 || xor_i8(-5i8, 3i8) != XOR_I8 { return 26u8; }
    if SADD_I8 != 127i8 || SADD_I8_LOW != i8::MIN { return 27u8; }
    if SSUB_I16 != i16::MIN || SSUB_U8 != 0u8 || SADD_U16 != u16::MAX { return 28u8; }
    if Bits::NOT != shr_u8(not_u8(0u8), 1u32) || Bits::LOW != i8::MIN { return 29u8; }
    0u8
}
