//! Writes and `&mut` borrows the checker allows: through a `mut` binding (a `let`, a parameter, a
//! tuple pattern or `mut self`) or a `&mut` reference, with no `&` on the way. See
//! `mut_allowed_match.tl` and `mut_allowed_std.tl` for those the prover does not take.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64, usize};

pub struct S { pub n: u64, pub pair: (u64, u64) }

impl S {
    fn set(&mut self, k: u64)
        ensures self.n == k
    {
        self.n = k;
    }

    fn set_through_self(&mut self) {
        self.set(2u64);
    }

    fn consumed(mut self) -> (r: u64) {
        self.n = 3u64;
        self.n
    }
}

fn set(x: &mut u64, k: u64)
    ensures *x == k
{
    *x = k;
}

fn reborrow(x: &mut u64) {
    set(&mut *x, 4u64);
    *x += 1u64;
}

fn fields(s: &mut S) {
    s.n = 1u64;
    s.pair.0 = 2u64;
    set(&mut s.pair.1, 3u64);
    s.set(4u64);
    s.set_through_self();
}

fn elems(a: &mut [u64; 2], t: &mut (u64, u64)) {
    a[0usize] = 1u64;
    a[1usize] = 1u64;
    t.0 = 5u64;
    set(&mut a[0usize], 6u64);
}

fn param(mut k: u64) -> (r: u64) {
    k = 7u64;
    k
}

pub fn main() -> u8 {
    let mut a = 1u64;
    a = 2u64;
    a += 1u64;
    set(&mut a, 3u64);
    reborrow(&mut a);
    let mut s = S { n: 0u64, pair: (0u64, 0u64) };
    s.n = 1u64;
    s.set(2u64);
    fields(&mut s);
    let r = &mut s;
    r.n = 9u64;
    let mut arr = [0u64; 2];
    let mut t = (0u64, 0u64);
    elems(&mut arr, &mut t);
    let (mut p, q) = (1u64, 2u64);
    p += q;
    let k = param(a);
    let c = S { n: 0u64, pair: (0u64, 0u64) };
    let d = c.consumed();
    let ok = a == 5u64 && s.n == 9u64 && s.pair.0 == 2u64 && s.pair.1 == 3u64
        && arr[0usize] == 6u64 && arr[1usize] == 1u64 && t.0 == 5u64
        && p == 3u64 && k == 7u64 && d == 3u64;
    if ok { 0u8 } else { 1u8 }
}
