//! H12 positive oracle: signed `saturating_add`/`saturating_sub` in executable code clamp at the
//! signed bounds and are exact inside them, in the contract model and in the compiled program.
#![oracle(pass)]

use lang::int::{i8, u8};

pub fn add_past_max(x: i8) -> (r: i8)
    requires x.cast_unsigned() == 127u8
    ensures r.cast_unsigned() == 127u8
{ x.saturating_add(1i8) }

pub fn sub_past_min(x: i8) -> (r: i8)
    requires x.cast_unsigned() == 128u8
    ensures r.cast_unsigned() == 128u8
{ x.saturating_sub(1i8) }

pub fn add_past_min(x: i8) -> (r: i8)
    requires x.cast_unsigned() == 128u8
    ensures r.cast_unsigned() == 128u8
{ x.saturating_add(255u8.cast_signed()) }

pub fn sub_past_max(x: i8) -> (r: i8)
    requires x.cast_unsigned() == 127u8
    ensures r.cast_unsigned() == 127u8
{ x.saturating_sub(255u8.cast_signed()) }

pub fn add_inside(x: i8) -> (r: i8)
    requires x.cast_unsigned() == 253u8
    ensures r.cast_unsigned() == 2u8
{ x.saturating_add(5i8) }

pub fn sub_inside(x: i8) -> (r: i8)
    requires x.cast_unsigned() == 2u8
    ensures r.cast_unsigned() == 253u8
{ x.saturating_sub(5i8) }

pub fn main() -> u8 {
    if add_past_max(127u8.cast_signed()).cast_unsigned() != 127u8 { return 1u8; }
    if sub_past_min(128u8.cast_signed()).cast_unsigned() != 128u8 { return 2u8; }
    if add_past_min(128u8.cast_signed()).cast_unsigned() != 128u8 { return 3u8; }
    if sub_past_max(127u8.cast_signed()).cast_unsigned() != 127u8 { return 4u8; }
    if add_inside(253u8.cast_signed()).cast_unsigned() != 2u8 { return 5u8; }
    if sub_inside(2u8.cast_signed()).cast_unsigned() != 253u8 { return 6u8; }
    0u8
}
