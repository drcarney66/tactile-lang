//! execution regression: short-circuit `&&` / `||` guarding an out-of-bounds slice index
//! (must NOT trap on `i == a.len()`, expected: `70`).

use lang::int::{u8, u64, usize};

fn safe_check(a: &[u64], i: usize) -> u64 {
    if i < a.len() && a[i] > 5u64 {
        a[i]
    } else if i >= a.len() || a[i] == 0u64 {
        40u64
    } else {
        10u64
    }
}

pub fn main() -> u8 {
    let arr: [u64; 3] = [3u64, 20u64, 0u64];
    let s = arr.as_slice();
    // safe_check(s, 3) = 40 (short-circuits both `&&` and `||`), safe_check(s, 1) = 20, safe_check(s, 0) = 10 => 70
    u8::truncate(safe_check(s, 3usize) + safe_check(s, 1usize) + safe_check(s, 0usize))
}
