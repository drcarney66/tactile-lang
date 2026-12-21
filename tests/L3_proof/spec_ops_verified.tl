//! H11/H12 positive oracle: literals keep their value, and wrapping, saturating, shift, cast and
//! subtraction operators have their exact machine meaning in laws and ghost functions.
#![oracle(pass)]

use lang::ghost_num::{Int, Nat};
use lang::int::{u8, u16, u32, u64, usize, i8, i32};
use lang::seq::Seq;

pub law big_literal_order() ensures 340282366920938463463374607431768211455 > 18446744073709551615 by decide;

pub law wrap_add_u8() ensures 200u8.wrapping_add(100u8) == 44u8 by decide;

pub law wrap_sub_u32() ensures 1u32.wrapping_sub(2u32) == 4294967295u32 by decide;

pub law wrap_add_below_max(x: u8) requires x < 255u8 ensures x.wrapping_add(1u8) == x + 1u8 by crush;

pub law sat_add_max() ensures 200u8.saturating_add(100u8) == 255u8 by decide;

pub law sat_sub_zero() ensures 100u8.saturating_sub(200u8) == 0u8 by decide;

pub law shl_in_range() ensures 1u64 << 63u32 == 9223372036854775808u64 by decide;

pub law shl_drops_high_bits() ensures 200u8 << 1u32 == 144u8 by decide;

pub law shr_halves() ensures 200u8 >> 1u32 == 100u8 by decide;

pub law shr_signed_nonneg() ensures (7i32 >> 1u32) == 3i32 by crush([]);

pub law sub_guarded(a: u32, b: u32) ensures b <= a ==> a - b <= a by crush;

pub law sub_add(a: u32, b: u32) requires b <= a ensures (a - b) + b == a by crush;

pub law pred_lt(a: u32) requires 1 <= a ensures a - 1 < a by crush;

pub law div_seven() ensures 7 / 2 == 3 by decide;

pub law div_le(a: u32, b: u32) requires 0 < b ensures a / b <= a by crush;

pub law cast_to_signed() ensures 255u8.cast_signed() == -1i8 by decide;

pub law truncate_300() ensures u8::truncate(300u32) == 44u8 by decide;

pub law truncate_widened(x: u8) ensures u8::truncate(x as u64) == x by crush;

pub law widen_to_nat(x: u64) ensures x as Nat == x by crush;

pub law narrow_in_range(x: u64) requires x <= 255 ensures u8::narrow(x) as u64 == x by crush;

pub law u8_domain() ensures forall x: u8 { x <= 255u8 } by crush;

pub open(pub) ghost fn inc_sat(x: u8) -> u8 { if x < 255u8 { x + 1u8 } else { x } }

pub open(pub) ghost fn wide(x: u8) -> u16 { (x as u16) + 1000u16 }

pub open(pub) ghost fn half(x: u32, y: u32) -> u32
    requires 0 < y
{ x / y }

pub law inc_sat_max() ensures inc_sat(255u8) == 255u8 by crush;

pub law wide_max() ensures wide(255u8) == 1255u16 by crush;

pub law half_seven() ensures half(7u32, 2u32) == 3u32 by crush;

pub open(pub) ghost fn bounded(x: Nat) -> u8
    requires x < 256
{ x }

pub law bounded_thirty() ensures bounded(30) as Nat == 30 by decide;

pub open(pub) ghost fn pow2(k: Nat) -> Nat decreases k { if k == 0 { 1 } else { 2 * pow2(k - 1) } }

/// A structurally recursive divisor is shown positive by induction.
pub open(pub) ghost fn shr_by(x: Nat, k: Nat) -> Nat { x / pow2(k) }

pub law shr_by_one() ensures shr_by(8, 1) == 4 by crush([shr_by, pow2]);

pub open(pub) ghost fn second(p: (u8, u8)) -> Nat { p.1 as Nat }

pub law tuple_slot_in_range() ensures second((0u8, 20u8 + 100u8)) == 120 by crush([second]);

pub open(pub) ghost fn pair() -> Seq<u8> { Seq::cons(20u8 + 100u8, Seq::singleton(3u8 + 4u8)) }

pub law seq_elem_widens() ensures pair().index_at(0) as u64 == 120u64 by crush([pair]);

/// Proof steps under a case split use the same operators as the statement.
pub law sub_under_case_split(a: Nat, b: Nat)
    ensures b <= a ==> (a - b) + b == a
{
    if b <= a {
        assert((a - b) + b == a);
        by crush
    } else {
        by crush
    }
}

pub fn main() -> u8 { 0u8 }
