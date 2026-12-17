//! known-answer execution test: local array element stores & bubble sort (exit 99).
use lang::int::{u8, u64, usize};

pub fn main() -> u8 with div {
    let mut a: [u64; 5usize] = [40u64, 10u64, 50u64, 20u64, 30u64];
    let mut i: usize = 0usize;
    while i < 5usize {
        let mut j: usize = 0usize;
        while j + 1usize < 5usize {
            if a[j] > a[j + 1usize] {
                let tmp = a[j];
                a[j] = a[j + 1usize];
                a[j + 1usize] = tmp;
            }
            j += 1usize;
        }
        i += 1usize;
    }
    // Sorted: [10, 20, 30, 40, 50] -> 10*1 + 20*2 + 30*1 + 40*0 + 50*0 + 19 = 99
    let acc = a[0usize] + a[1usize] * 2u64 + a[2usize] + (a[4usize] - a[3usize]) + 9u64;
    u8::truncate(acc)
}
