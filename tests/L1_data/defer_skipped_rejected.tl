//! Elaboration drops `defer` blocks, so the write of 7 is missing from Core0 and from the
//! object. It used to pass and exit 3.
#![oracle(rejected)]

fn set(x: &mut u64) {
    defer { *x = 7u64; }
    *x = 3u64;
}

fn main() -> u8 {
    let mut x = 0u64;
    set(&mut x);
    u8::truncate(x)
}
