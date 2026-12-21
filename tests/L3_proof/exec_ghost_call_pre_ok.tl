//! Ghost calls whose `requires` their path, guard or invariant implies are proven.
#![oracle(pass)]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn guarded(a: u64)
    requires a < 10u64 ==> small(a) == a
{ let ghost y = if a < 10u64 { small(a) } else { 0u64 }; }

fn asserted(a: u64) requires a < 100u64 { assert(a < 10u64 ==> small(a) == a); }

fn preconditioned(a: u64)
    requires a < 10u64
    ensures small(a) == a
{ let ghost y = small(a); }

ghost fn lem(x: u64)
    requires x < 10u64
{ }
fn lemma_call() { ghost { lem(3u64); } }

fn looped(n: u64) {
    let mut i: u64 = 0u64;
    while i < n
        invariant i <= n
        decreases n - i
    { if i < 10u64 { let ghost y = small(i); } i += 1u64; }
}

fn invariant_call() {
    let mut i: u64 = 0u64;
    while i < 3u64
        invariant i <= 3u64
        invariant small(i) == i
        decreases 3u64 - i
    { i += 1u64; }
}
pub fn main() -> u8 { 0u8 }
