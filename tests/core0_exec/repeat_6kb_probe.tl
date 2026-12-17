//! gate test: `[val; N]` repeat array allocates a real `6,144`-byte stack frame
//! (`[0u64; 768usize]`), executes `machine::a64::probes` 4 KB stack-clash probe prologue,
//! and reads/writes across the full array (`exit 77`).
use lang::int::{u8, u64, usize};

fn big_frame(idx: usize, v: u64) -> u64 {
    let mut arr: [u64; 768usize] = [0u64; 768usize];
    arr[0usize] = 11u64;
    arr[384usize] = v;
    arr[767usize] = 22u64;
    arr[0usize] + arr[idx] + arr[767usize]
}

pub fn main() -> u8 {
    // 11 + 44 + 22 = 77
    u8::truncate(big_frame(384usize, 44u64))
}
