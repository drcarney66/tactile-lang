//! x86_64 execution test: which functions the layout listing claims are shape v1. Each function
//! below but `main` is v1 or has one property that rules it out. `tools/x64_exec_test.sh` compares
//! the verdicts with `golden/shape_reasons.layout`.
//! expect: 0
use lang::int::{u8, u64, usize};

pub enum K { A, B, C }

// Six parameter words in registers, and seven, which go to memory.
fn six(a: u64, s: &[u64], b: u64, t: &[u64]) -> u64 { a + s[0usize] + b + t[0usize] }
fn seven(a: u64, s: &[u64], b: u64, t: &[u64], c: u64) -> u64 { six(a, s, b, t) + c }

// A frame between 1024 and 4096 bytes is v1 in a leaf. A caller with one touches the stack in its
// prologue, and a frame over 4096 bytes is probed.
fn leaf_frame(k: u64) -> u64 { let a = [k; 200usize]; a[199usize] }
fn touched_frame(k: u64) -> u64 { let a = [k; 200usize]; leaf_frame(a[199usize]) }
fn probed_frame(k: u64) -> u64 { let a = [k; 600usize]; a[599usize] }

fn wide_block(n: u64) -> u64 {
    let mut a = 0u64;
    let mut b = 1u64;
    let mut c = 2u64;
    let mut d = 3u64;
    let mut e = 4u64;
    let mut f = 5u64;
    let mut g = 6u64;
    let mut h = 7u64;
    let mut i = 0u64;
    while i < n
        decreases n - i
    {
        a += b + c + d + e + f + g + h;
        i += 1u64;
    }
    a
}

fn switched(k: u64) -> u64 {
    let e = if k == 0u64 { K::A } else if k == 1u64 { K::B } else { K::C };
    match e { K::A => 10u64, K::B => 20u64, K::C => 30u64 }
}

fn row_param(m: &[[u64; 2usize]]) -> u64 { m[0usize][1usize] }

fn array_block(n: u64) -> u64 {
    let mut a = [1u64, 2u64];
    let mut i = 0u64;
    while i < n
        decreases n - i
    {
        a[0usize] += a[1usize];
        i += 1u64;
    }
    a[0usize]
}

// One arm of the `if` hands the join block an array where it takes a slice.
fn converts(c: bool, t: &[u64]) -> u64 { let s: &[u64] = if c { &[5u64, 6u64] } else { t }; s[1usize] }

// Writing the `&mut` argument back into the array checks its length, which Core0 does not.
fn bump(s: &mut [u64]) { s[0usize] += 1u64; }
fn writes_back() -> u64 { let mut a = [1u64, 2u64]; bump(&mut a); a[0usize] * 10u64 + a[1usize] }

pub fn main() -> u8 {
    let x: [u64; 2usize] = [7u64, 8u64];
    if six(1u64, &x, 2u64, &x) != 17u64 { return 1u8; }
    if seven(1u64, &x, 2u64, &x, 3u64) != 20u64 { return 2u8; }
    if leaf_frame(4u64) != 4u64 { return 3u8; }
    if touched_frame(5u64) != 5u64 { return 4u8; }
    if probed_frame(6u64) != 6u64 { return 5u8; }
    if wide_block(2u64) != 56u64 { return 6u8; }
    if switched(1u64) != 20u64 { return 7u8; }
    let rows = [[1u64, 2u64], [3u64, 4u64]];
    if row_param(&rows) != 2u64 { return 8u8; }
    if array_block(2u64) != 5u64 { return 9u8; }
    if converts(true, &x) != 6u64 { return 10u8; }
    if converts(false, &x) != 8u64 { return 11u8; }
    if writes_back() != 22u64 { return 12u8; }
    0u8
}
