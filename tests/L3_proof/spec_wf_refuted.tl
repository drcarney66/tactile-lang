//! L3_proof negative oracle: Dafny left-to-right specification well-formedness (`spec_wf`)
//! refutation on unguarded `xs[i - 1]` and `Int -> Nat` (`0 <= i - 1`) before its guard.
#![oracle(refuted("unguarded_index.wf(bad_bounds: xs[i - 1])"))]

use lang::ghost_num::Nat;
use lang::int::{u64, usize};

/// Positive contrast: left-to-right `i > 0 && i <= xs.len()` establishes both `0 <= i - 1`
/// (`Int -> Nat`) and `i - 1 < xs.len()` BEFORE `xs[i - 1]` is checked.
pub fn guarded_index(xs: &[u64], i: usize) -> (v: u64)
    requires ok_bounds: i > 0 && i <= xs.len() && xs[i - 1] > 0
    ensures v > 0u64
{
    xs[i - 1usize]
}

/// Positive contrast: `requires b <= a` discharges the `Int -> Nat` obligation `0 <= a - b`.
pub open(pub) ghost fn guarded_nat_diff(a: Nat, b: Nat) -> Nat
    requires b <= a
{
    a - b
}

/// Negative target: places `xs[i - 1]` to the LEFT of `i > 0 && i <= xs.len()` in `requires`.
///
/// Under left-to-right `spec_wf`, the left operand of `&&` does NOT assume the right operands:
/// `i - 1` has exact type `Int` in a `Nat` slice-index position, so `unguarded_index.wf(bad_bounds:
/// xs[i - 1])` owes both `0 <= i - 1` (`Int -> Nat`) and `i - 1 < xs.len()`. `pcb/native` refutes
/// this obligation (for example on `xs = [], i = 0`).
pub fn unguarded_index(xs: &[u64], i: usize) -> (v: u64)
    requires bad_bounds: xs[i - 1] > 0 && i > 0 && i <= xs.len()
    ensures v > 0u64
{
    xs[i - 1usize]
}
