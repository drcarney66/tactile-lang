//! Moving a `&mut` into a local copies the value, so the write of 7 is lost. It used to pass
//! and exit 1.
#![oracle(rejected)]

fn bump(x: &mut u64) {
    let s = x;
    *s = 7u64;
}

fn main() -> u8 {
    let mut x = 1u64;
    bump(&mut x);
    u8::truncate(x)
}
