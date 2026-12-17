//! Userland target extension operation `#[ext_op(clz64_def)]` and AArch64 selection rule
//! `#[rule] law sel_clz` (`examples/clz64.tl`).
//!
//! Demonstrates:
//! - Binding a pure target value operation to a total, `pub open(pub) ghost fn clz64_def`
//!   via `#[ext_op(clz64_def)]` (lowering to `CoreOp::Ext`, never `asm fn`);
//! - Proving the AArch64 instruction-selection rule `#[rule] pub law sel_clz` once against the
//!   `tcb::spec::isa::a64::conv::k_clz` by `decide`;
//! - Calling `clz64` from verified user code (`floor_log2_u64` and `bit_width_u64`) whose
//!   specifications reason purely through `clz64_def`.

use lang::ghost_num::Int;
use lang::int::{u8, u64};
use std::num::leading_zeros_nat;
use tactics_api::attrs::rule;
use tcb::spec::isa::a64::conv as a64;

/// Cross-crate transparent specification of 64-bit count-leading-zeros.
pub open(pub) ghost fn clz64_def(x: u64) -> u64 {
    x.leading_zeros() as u64
}

/// Target-selectable 64-bit count-leading-zeros extension operation (`CoreOp::Ext`).
#[ext_op(clz64_def)]
pub fn clz64(x: u64) -> (n: u64)
    ensures n == clz64_def(x);

/// AArch64 instruction-selection rule matching `clz64_def(x)` to the `clz x_d, x_n` (`a64::k_clz`).
#[rule]
pub law sel_clz(x: u64)
    ensures clz64_def(x) == a64::k_clz(x)
    by decide;

/// `clz64` always returns a count in `0..=64`.
pub law clz64_bounded(x: u64)
    ensures clz64(x) <= 64u64
    by crush([clz64::ensures(x), clz64_def, u64::leading_zeros::ensures(x)]);

/// `clz64(0u64)` equals `64u64`, and `clz64(1u64)` equals `63u64`.
pub law clz64_edges()
    ensures clz64(0u64) == 64u64 && clz64(1u64) == 63u64
    by decide;

/// Minimum number of bits needed to represent `x` (`0` for `x == 0`, otherwise `64 - clz64(x)`).
pub fn bit_width_u64(x: u64) -> (w: u64)
    ensures (w as Int) == 64 - clz64_def(x)
    ensures w <= 64u64
{
    let lz = clz64(x);
    assert lz <= 64u64 by clz64_bounded(x);
    64u64 - lz
}

/// Floor base-2 logarithm of a positive `u64` computed in two instructions (`clz` + `sub`).
pub fn floor_log2_u64(x: u64) -> (k: u64)
    requires x > 0u64
    ensures k < 64u64 && (k as Int) == 63 - clz64_def(x)
{
    let lz = clz64(x);
    assert lz <= 63u64
        by crush([clz64::ensures(x), clz64_def, u64::leading_zeros::ensures(x), leading_zeros_nat]);
    63u64 - lz
}

/// Exercises `clz64`, `bit_width_u64`, and `floor_log2_u64`.
pub fn main() -> (code: u8)
    ensures code == 0u8
{
    let a = clz64(0u64);
    let b = bit_width_u64(255u64);
    let c = floor_log2_u64(1024u64);
    if a == 64u64 && b == 8u64 && c == 10u64 {
        0u8
    } else {
        1u8
    }
}

/// Release check confirming `main()` returns `0u8`.
pub law main_returns_zero()
    ensures main() == 0u8
    by eval([main::body, bit_width_u64::body, floor_log2_u64::body]);
