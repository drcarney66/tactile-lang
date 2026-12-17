//! Looped trailing-zero `u32` limb trimmer verified against a zero-axiom Lean 4 specification
//! (`Spec.lean`) bound via `#[kernel("...")]` (`examples/trim_loop/main.tl`).

use lang::int::{u8, u32, usize};

/// External Lean 4 top-level specification bound via `#[kernel("TrimSpec.trimLen")]` (`Spec.lean`).
#[kernel("TrimSpec.trimLen")]
pub ghost fn spec_trim_len(limbs: &[u32]) -> usize;

/// External Lean 4 prefix specification bound via `#[kernel("TrimSpec.trimLenPrefix")]` (`Spec.lean`).
#[kernel("TrimSpec.trimLenPrefix")]
pub ghost fn spec_trim_len_prefix(limbs: &[u32], n: usize) -> usize;

/// Computes the canonical length of `limbs` after stripping trailing zero `u32` limbs.
pub fn trim_limbs_len(limbs: &[u32]) -> (n: usize)
    ensures n <= limbs.len() && n == spec_trim_len(limbs)
{
    let mut n: usize = limbs.len();
    while n > 0usize
        invariant n <= limbs.len() && spec_trim_len_prefix(limbs, n) == spec_trim_len(limbs)
        decreases n
    {
        if limbs[n - 1usize] != 0u32 {
            return n;
        }
        n -= 1usize;
    }
    n
}

/// Exercises `trim_limbs_len` on all-zeros, trailing-zeros, non-zero-tail, and empty inputs.
pub fn main() -> u8 {
    let zeros: [u32; 3] = [0u32, 0u32, 0u32];
    let trailing: [u32; 3] = [7u32, 0u32, 0u32];
    let nonzero_tail: [u32; 3] = [1u32, 0u32, 5u32];
    let empty: [u32; 0] = [];
    let a = trim_limbs_len(&zeros);
    let b = trim_limbs_len(&trailing);
    let c = trim_limbs_len(&nonzero_tail);
    let d = trim_limbs_len(&empty);
    if a == 0usize && b == 1usize && c == 3usize && d == 0usize {
        0u8
    } else {
        1u8
    }
}

/// Release check confirming `main()` returns `0u8`.
pub law main_returns_run()
    ensures main() == 0u8
    by crush;
