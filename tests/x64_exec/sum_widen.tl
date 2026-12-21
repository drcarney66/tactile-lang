//! x86_64 execution test: the widening `u32` sum of `examples/sum_loop`, without its contracts.
//! `tools/x64_exec_test.sh` also compares the shape-v1 layout of `sum_u32_widened` with
//! `golden/sum_u32_widened.layout`.
//! expect: 0
use lang::int::{u8, u32, u64, usize};

pub fn sum_u32_widened(xs: &[u32]) -> u64 {
    let mut i: usize = 0usize;
    let mut acc: u64 = 0u64;
    let n = xs.len();
    while i < n
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i] as u64);
        i += 1usize;
    }
    acc
}

pub fn main() -> u8 {
    let empty: [u32; 0] = [];
    let single: [u32; 1] = [42u32];
    let multi: [u32; 4] = [10u32, 20u32, 30u32, 40u32];
    let high: [u32; 2] = [0xffff_ffffu32, 0xffff_ffffu32];
    if sum_u32_widened(&empty) != 0u64 { return 1u8; }
    if sum_u32_widened(&single) != 42u64 { return 2u8; }
    if sum_u32_widened(&multi) != 100u64 { return 3u8; }
    if sum_u32_widened(&high) != 0x1_ffff_fffeu64 { return 4u8; }
    0u8
}
