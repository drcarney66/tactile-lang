//! H13b positive oracle: every new owner of an array gets its own elements. With the copies
//! aliased, `stale_index` read out of bounds although its bounds check was proved.
#![oracle(pass)]
#![run(187)]

use lang::int::{u64, usize};

struct Holder { v: [u64; 2], n: u64 }

fn bump(mut a: [u64; 2]) -> (r: u64) {
    a[0usize] = 50u64;
    a[0usize]
}

fn give(v: u64) -> (r: [u64; 2]) {
    [v, v]
}

fn stale_index() -> (r: u64) {
    let t = [7u64, 8u64, 9u64, 10u64];
    let mut a = [0usize, 0usize];
    let b = a;
    a[1usize] = 100000usize;
    t[b[1usize]]
}

pub fn main() -> (r: u64) {
    let mut a = [1u64, 2u64];
    let b = a;
    a[0usize] = 9u64;
    let h = Holder { v: a, n: 3u64 };
    a[1usize] = 8u64;
    let c = bump(a);
    let hv = h.v[1usize];
    let mut d = h;
    d.v[0usize] = 4u64;
    let x = give(5u64);
    let mut y = x;
    y[1usize] = 6u64;
    let s = stale_index()
        .wrapping_mul(100u64).wrapping_add(b[0usize])
        .wrapping_mul(10u64).wrapping_add(a[0usize])
        .wrapping_mul(10u64).wrapping_add(hv)
        .wrapping_mul(10u64).wrapping_add(d.v[0usize])
        .wrapping_mul(100u64).wrapping_add(c)
        .wrapping_mul(10u64).wrapping_add(x[1usize])
        .wrapping_mul(10u64).wrapping_add(y[1usize]);
    s % 251u64
}
