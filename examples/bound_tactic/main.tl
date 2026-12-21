//! Client crate discharging linear-bound laws and contracts with the userland `#[tactic]`
//! `bound` registered in `tl.toml` `[proof] tactics` (`examples/bound_tactic/main.tl`).

mod bound;

use crate::bound::{bound, bound_with_pivots};
use lang::ghost_num::{Int, Nat};
use lang::int::{u8, u32, u64, usize};

/// Window fit law: a length that fits after `base` ends within `cap`.
pub law window_fits(base: u64, len: u64, cap: u64)
    requires base <= cap && len <= cap - base
    ensures base + len <= cap
    by bound;

/// Three-way slice partition preserves the total length across `[0..a]`, `[a..b]`, and `[b..n]`.
pub law partition_lengths(a: Nat, b: Nat, n: Nat)
    requires a <= b && b <= n
    ensures a + (b - a) + (n - b) == n
    by bound;

/// Demonstrates passing a comptime `u32` pivot cap to `bound_with_pivots`.
pub law ring_slack(head: Int, len: Int, cap: Int)
    requires 0 <= head && head < cap && 0 <= len && len <= cap
    ensures (cap - len) >= 0 && head + len < 2 * cap
    by bound_with_pivots(256u32);

/// External Lean 4 specification bound via `#[kernel("Spec.clamp")]` (`Spec.lean`).
#[kernel("Spec.clamp")]
pub ghost fn spec_clamp(x: u64, lo: u64, hi: u64) -> u64;

/// Clamps `x` into the closed interval `[lo, hi]`, discharging the postcondition via `by bound`.
pub fn clamp_u64(x: u64, lo: u64, hi: u64) -> (r: u64)
    requires lo <= hi
    ensures lo <= r && r <= hi && r == spec_clamp(x, lo, hi) by bound
{
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

/// External Lean 4 arity-2 specification bound via `#[kernel("Spec.min2")]` (`Spec.lean`).
#[kernel("Spec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

/// Returns the smaller of `a` and `b`, discharging the postcondition via `by bound`.
pub fn min_u64(a: u64, b: u64) -> (r: u64)
    ensures r <= a && r <= b && r == spec_min2(a, b) by bound
{
    if a < b {
        a
    } else {
        b
    }
}

/// External Lean 4 arity-4 specification bound via `#[kernel("Spec.selectBand")]` (`Spec.lean`).
#[kernel("Spec.selectBand")]
pub ghost fn spec_select_band(x: u64, lo: u64, mid: u64, hi: u64) -> u64;

/// Maps `x` into bands delimited by `lo <= mid <= hi`, discharging the postcondition via `by bound`.
pub fn select_band_u64(x: u64, lo: u64, mid: u64, hi: u64) -> (r: u64)
    requires lo <= mid && mid <= hi
    ensures lo <= r && r <= hi && r == spec_select_band(x, lo, mid, hi) by bound
{
    if x < lo {
        lo
    } else if x < mid {
        mid
    } else if x > hi {
        hi
    } else {
        x
    }
}

/// Computes the remaining free capacity in a fixed buffer of length `cap` holding `used` items.
pub fn remaining_cap(used: usize, cap: usize) -> (free: usize)
    requires used <= cap
    ensures used + free == cap by bound
{
    cap - used
}

/// Exercises `clamp_u64`, `min_u64`, `select_band_u64`, and `remaining_cap`.
pub fn main() -> u8 {
    let a = clamp_u64(150u64, 10u64, 100u64);
    let b = clamp_u64(42u64, 10u64, 100u64);
    let c = remaining_cap(12usize, 64usize);
    let m1 = min_u64(9u64, 25u64);
    let m2 = min_u64(25u64, 9u64);
    let s1 = select_band_u64(5u64, 10u64, 50u64, 100u64);
    let s2 = select_band_u64(25u64, 10u64, 50u64, 100u64);
    let s3 = select_band_u64(75u64, 10u64, 50u64, 100u64);
    let s4 = select_band_u64(150u64, 10u64, 50u64, 100u64);
    if a == 100u64
        && b == 42u64
        && c == 52usize
        && m1 == 9u64
        && m2 == 9u64
        && s1 == 10u64
        && s2 == 50u64
        && s3 == 75u64
        && s4 == 100u64
    {
        0u8
    } else {
        1u8
    }
}

/// Release check confirming `main()` returns `0u8`.
pub law main_returns_zero()
    ensures main() == 0u8
    by eval([main::body, clamp_u64::body, min_u64::body, select_band_u64::body, remaining_cap::body]);
