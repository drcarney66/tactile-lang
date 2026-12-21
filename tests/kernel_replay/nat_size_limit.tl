//! Kernel negative oracle: a `Nat` operation past Lean's 128 MiB size limit is refused by the
//! kernel (`natSizeExceeded`), not evaluated to a truncated value or accepted unevaluated.
#![oracle(precheck_err("natSizeExceeded"))]

use lang::ghost_num::Nat;
use lang::int::u32;

/// Provable by `decide` only if the kernel evaluates `2 ^ 16777217`.
pub law pow_over_limit()
    ensures (2 as Nat).pow(16777217 as Nat) > 0
{
    by decide
}

pub fn main() -> u32 { 0u32 }
