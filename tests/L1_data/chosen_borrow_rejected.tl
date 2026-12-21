//! A `&mut` chosen by `if` is not written back after the call. It used to pass and exit 1.
#![oracle(rejected)]

fn set(s: &mut u64) { *s = 7u64; }

fn main() -> u8 {
    let mut x = 1u64;
    let mut y = 2u64;
    set(if y == 2u64 { &mut x } else { &mut y });
    u8::truncate(x)
}
