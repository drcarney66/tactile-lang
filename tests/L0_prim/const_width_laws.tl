//! Laws compute constants at their width: signed complement, shifts, division, casts, truncation,
//! wrapping and saturation, up to 64 bits.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u16, u32, u64, i8, i16, i32, i64};

const C: i8 = -5i8;
const W: i8 = 127i8.wrapping_add(1i8);
const S: i8 = 100i8.saturating_sub(-100i8);
const T: i8 = (-100i8).saturating_add(-100i8);

law complement()
    ensures !0i8 == -1i8 && !C == 4i8 && (!5i32) == -6i32 && (!i64::MIN) == i64::MAX
{}

law shifts()
    ensures (-128i8 >> 3u32) == -16i8 && (64i8 << 1u32) == -128i8 && (-1i16 << 15u32) == i16::MIN
{}

law shifts_wide()
    ensures (1i64 << 63u32) == i64::MIN && C >> 1u32 == -3i8 && C << 1u32 == -10i8
{}

law casts()
    ensures i8::MIN.cast_unsigned() == 128u8 && C.cast_unsigned() == 251u8
        && (-1i64).cast_unsigned() == u64::MAX && u64::MAX.cast_signed() == -1i64
{}

law division()
    ensures -7i8 / 2i8 == -3i8 && -7i8 % 2i8 == -1i8
{}

law truncation()
    ensures u8::truncate(-1i32) == 255u8 && i16::truncate(0x18000u32) == i16::MIN
{}

law wrapping()
    ensures W == -128i8 && i8::MIN.wrapping_neg() == i8::MIN && i64::MIN.wrapping_sub(1i64) == i64::MAX
{}

law saturation()
    ensures S == 127i8 && T == -128i8
{}

law limits()
    ensures u8::BITS == 8u32 && u8::MIN == 0u8 && i8::MAX.cast_unsigned() == 127u8
{}

pub fn main() -> u8 {
    0u8
}
