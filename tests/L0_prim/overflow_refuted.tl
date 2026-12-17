//! L0_prim negative oracle: checked `u64` addition overflow refuted with a concrete `pcb/native`
//! counterexample run at anchor `naive_midpoint.overflow(lo + hi)`.
#![oracle(refuted("naive_midpoint.overflow(lo + hi)"))]

use lang::ghost_num::Int;
use lang::int::u64;

/// Buggy midpoint formula `(lo + hi) / 2u64`: `lo + hi` overflows `u64::MAX` for inputs satisfying
/// `requires lo <= hi` (for example `lo = 0x8000_0000_0000_0000u64, hi = 0x8000_0000_0000_0000u64`).
///
/// The prover refutes `naive_midpoint.overflow(lo + hi)` via `pcb/native` (`run_fun`) and emits
/// `error[refuted]` with a concrete `= run:` counterexample.
pub fn naive_midpoint(lo: u64, hi: u64) -> (m: u64)
    requires lo <= hi
    ensures lo <= m && m <= hi
    ensures (m as Int) == ((lo as Int) + (hi as Int)) / 2
{
    (lo + hi) / 2u64
}
