//! Overflow-free midpoint over `u64`.
//!
//! Demonstrates a function contract with exact ghost arithmetic over `Int`: the checked
//! subtraction `hi - lo` and checked addition `lo + (hi - lo) / 2` both discharge from
//! `requires lo <= hi`, leaving zero runtime overflow checks after proof.

use lang::int::{u8, u64};

/// Overflow-free midpoint of `[lo, hi]`.
///
/// Compiles to a subtraction, shift, and addition with no overflow checks after proof.
pub fn midpoint(lo: u64, hi: u64) -> (m: u64)
    requires lo <= hi
    ensures lo <= m && m <= hi
{
    lo + (hi - lo) / 2u64
}

/// The midpoint of a singleton interval `[x, x]` is `x`, proved from `midpoint`'s contract alone.
pub law midpoint_same(x: u64)
    ensures midpoint(x, x) == x
    by lia;

/// Near-`u64::MAX` test bounds where `(lo + hi) / 2` would overflow `u64`.
pub const NEAR_MAX_LO: u64 = u64::MAX - 2u64;
/// Exact midpoint of `[NEAR_MAX_LO, u64::MAX]`.
pub const NEAR_MAX_MID: u64 = u64::MAX - 1u64;

/// Evaluates `midpoint` near `u64::MAX` where `(lo + hi) / 2` would overflow.
pub law midpoint_near_max()
    ensures midpoint(NEAR_MAX_LO, u64::MAX) == NEAR_MAX_MID
    by eval([midpoint::body]);

/// Exercises `midpoint` on ordinary and near-`u64::MAX` inputs.
pub fn main() -> u8 {
    let a = midpoint(10u64, 20u64);
    let b = midpoint(NEAR_MAX_LO, u64::MAX);
    if a == 15u64 && b == NEAR_MAX_MID {
        0u8
    } else {
        1u8
    }
}

/// Confirms `main` exits with `0u8`.
pub law main_ok()
    ensures main() == 0u8
    by eval([main::body, midpoint::body]);
