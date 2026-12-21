//! `==` through references compares the values referred to, not the addresses, and slices and
//! arrays compare by length and content. The back end may refuse a unit, but what it emits must
//! run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

struct Item {
    id: u64,
    weight: u64,
}

struct Holder<'a> {
    n: &'a u64,
    name: &'a str,
}

fn same_ref(a: &u64, b: &u64) -> bool {
    a == b
}

fn same_ref_ref(a: &&u64, b: &&u64) -> bool {
    a == b
}

fn differ_ref(a: &u64, b: &u64) -> bool {
    a != b
}

fn check_refs(k: u64) -> u8 {
    let x = k;
    let y = k;
    let z = k.wrapping_add(1u64);
    if !same_ref(&x, &y) { return 1u8; }
    if same_ref(&x, &z) { return 2u8; }
    if differ_ref(&x, &y) { return 3u8; }
    let rx = &x;
    let ry = &y;
    if !same_ref_ref(&rx, &ry) { return 4u8; }
    let h1 = Holder { n: &x, name: "abc" };
    let h2 = Holder { n: &y, name: "abc" };
    if h1 != h2 { return 5u8; }
    let h3 = Holder { n: &z, name: "abc" };
    if h1 == h3 { return 6u8; }
    let h4 = Holder { n: &x, name: "abd" };
    if h1 == h4 { return 7u8; }
    0u8
}

fn same_slice(a: &[u64], b: &[u64]) -> bool {
    a == b
}

fn check_slices(k: u64) -> u8 {
    let a: [u64; 3] = [1u64, 2u64, k];
    let b: [u64; 3] = [1u64, 2u64, k];
    let c: [u64; 3] = [1u64, 2u64, k.wrapping_add(1u64)];
    let d: [u64; 2] = [1u64, 2u64];
    if !same_slice(&a, &b) { return 1u8; }
    if same_slice(&a, &c) { return 2u8; }
    if same_slice(&a, &d) { return 3u8; }
    if a != b { return 4u8; }
    if a == c { return 5u8; }
    0u8
}

fn check_arrays(k: u64) -> u8 {
    let a = [Item { id: 1u64, weight: 5u64 }, Item { id: 2u64, weight: k }];
    let b = [Item { id: 1u64, weight: 5u64 }, Item { id: 2u64, weight: k }];
    let c = [Item { id: 1u64, weight: 5u64 }, Item { id: 2u64, weight: k.wrapping_add(1u64) }];
    if a != b { return 1u8; }
    if a == c { return 2u8; }
    0u8
}

pub fn main() -> u8 {
    let r = check_refs(7u64);
    if r != 0u8 { return r; }
    let s = check_slices(9u64);
    if s != 0u8 { return 20u8.wrapping_add(s); }
    let t = check_arrays(3u64);
    if t != 0u8 { return 40u8.wrapping_add(t); }
    0u8
}
