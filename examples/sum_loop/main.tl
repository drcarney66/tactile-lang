//! Forward accumulating `&[u32]` widening sum verified against a zero-axiom Lean 4 specification
//! (`Spec.lean`) bound via `#[kernel("...")]` (`examples/sum_loop/main.tl`).

use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};

/// External Lean 4 top-level specification bound via `#[kernel("SumSpec.sumList")]` (`Spec.lean`).
#[kernel("SumSpec.sumList")]
pub ghost fn spec_sum_list(xs: &[u32]) -> u64;

/// External Lean 4 prefix specification bound via `#[kernel("SumSpec.sumPrefix")]` (`Spec.lean`).
#[kernel("SumSpec.sumPrefix")]
pub ghost fn spec_sum_prefix(xs: &[u32], i: usize) -> u64;

/// Computes the widening `u64` wrapping sum of all `u32` elements in `xs`.
pub fn sum_u32_widened(xs: &[u32]) -> (acc: u64)
    ensures acc == spec_sum_list(xs)
{
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let n = xs.len();
    while i < n
        invariant (i as Nat) <= xs.view().len()
        invariant acc == spec_sum_prefix(xs, i)
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
    }
    acc
}

/// Exercises `sum_u32_widened` on empty, single, multi-element, and high-bit widening inputs.
pub fn main() -> u8 {
    let empty: [u32; 0] = [];
    let single: [u32; 1] = [42u32];
    let multi: [u32; 4] = [10u32, 20u32, 30u32, 40u32];
    let high: [u32; 2] = [0xffff_ffffu32, 0xffff_ffffu32];
    let a = sum_u32_widened(&empty);
    let b = sum_u32_widened(&single);
    let c = sum_u32_widened(&multi);
    let d = sum_u32_widened(&high);
    if a == 0u64 && b == 42u64 && c == 100u64 && d == 0x1_ffff_fffeu64 {
        0u8
    } else {
        1u8
    }
}

/// Release check confirming `main()` returns `0u8`.
pub law main_returns_run()
    ensures main() == 0u8
    by crush;
