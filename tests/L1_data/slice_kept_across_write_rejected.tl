//! A shared slice kept across a loop iteration that overwrites the array it borrows. The back
//! end cannot give it a value-preserving representation; no layer may let this pass.
#![oracle(rejected)]

use lang::int::{u8, u64, usize};

fn view(x: &[u64]) -> &[u64] {
    x
}

pub fn kept() -> u64 with trap {
    let mut a: [u64; 2] = [1u64, 2u64];
    let z: [u64; 2] = [0u64, 0u64];
    let mut s: &[u64] = view(&z);
    let mut i: u64 = 0u64;
    while i < 3u64
        decreases 3u64 - i
    {
        let t: &[u64] = view(&a);
        if i == 0u64 {
            s = t;
        }
        a[0usize] = a[0usize] + 1u64;
        i += 1u64;
    }
    s[0usize] * 10u64 + a[0usize]
}

pub fn main() -> u8 with trap {
    u8::truncate(kept())
}
