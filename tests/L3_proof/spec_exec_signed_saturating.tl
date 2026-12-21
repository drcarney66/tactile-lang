//! H12: signed `saturating_add` saturates at the signed maximum in executable code and in its
//! contract model (both used to use unsigned saturation).
#![oracle(unproved("proof failed for law `past_max`"))]

use lang::int::{i8, u8};

pub fn past_max(x: i8) -> (r: i8)
    requires x.cast_unsigned() == 127u8
    ensures r.cast_unsigned() == 128u8
{ x.saturating_add(1i8) }

pub fn main() -> u8 { 0u8 }
