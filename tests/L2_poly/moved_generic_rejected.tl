//! A value of an unbounded type parameter used twice. The borrow pass took it for `Copy` in a
//! single file, and this proved `pass`.
#![oracle(rejected)]

fn dup<T>(a: T) -> (T, T) {
    let x = a;
    let y = a;
    (x, y)
}

fn main() -> u8 {
    let p = dup(1u32);
    0u8
}
